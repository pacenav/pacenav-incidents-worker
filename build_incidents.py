#!/usr/bin/env python3
"""
PaceNav live road incidents aggregator for Spain (DGT v3.7 + SCT + DT-GV).
Publishes a compact gzipped snapshot (v1/es.json.gz) and a 7-day rolling
status/metrics history (v1/history_es.json.gz) to Cloudflare R2.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import logging
import math
import os
import signal
import sys
import time
from datetime import datetime, timezone
from typing import Any

import boto3
import requests
from lxml import etree

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%Y-%m-%d %H:%M:%S",
)
log = logging.getLogger("pacenav-incidents")

FEEDS: dict[str, str] = {
    "DGT": "https://nap.dgt.es/datex2/v3/dgt/SituationPublication/datex2_v37.xml",
    "SCT": "https://nap.dgt.es/datex2/sct/SituationPublication/all/content.xml",
    "GV": "https://nap.dgt.es/datex2/dt-gv/SituationPublication/all/content.xml",
}

XSI_TYPE = "{http://www.w3.org/2001/XMLSchema-instance}type"
USER_AGENT = "PaceNav-Incidents/1.0 (+https://nialva.com)"

# Bounding box covering mainland Spain, Balearics, Canaries, Ceuta & Melilla
LAT_MIN, LAT_MAX = 27.0, 44.5
LON_MIN, LON_MAX = -19.0, 5.0

COMPASS_BEARING: dict[str, int] = {
    "northBound": 0,
    "northEastBound": 45,
    "eastBound": 90,
    "southEastBound": 135,
    "southBound": 180,
    "southWestBound": 225,
    "westBound": 270,
    "northWestBound": 315,
}

SEV_RANK: dict[str, int] = {
    "CRITICAL": 4,
    "HIGH": 3,
    "MEDIUM": 2,
    "LOW": 1,
}

INCIDENT_TYPES: tuple[str, ...] = (
    "ACCIDENT",
    "ROAD_CLOSED",
    "STOPPED_VEHICLE",
    "OBSTACLE",
    "ROADWORKS",
    "WEATHER",
)

DEFAULT_INTERVAL_SEC = 120
DEFAULT_HEARTBEAT_SEC = 300
DEFAULT_TTL_SEC = 900
SOURCE_STALE_FALLBACK_SEC = 900

HISTORY_SAMPLE_SEC = 300          # 1 sample every 5 min
HISTORY_RETENTION_SEC = 7 * 86400 # 7 days (~2016 samples, ~20 KB gz)
HISTORY_EVENTS_RETENTION_SEC = 14 * 86400
HISTORY_MAX_EVENTS = 200
GAP_EVENT_THRESHOLD_SEC = 600     # >10 min gap logged as WORKER outage


def local_name(el: etree._Element) -> str:
    return etree.QName(el).localname if isinstance(el.tag, str) else ""


def strip_ns_prefix(val: str | None) -> str:
    if not val:
        return ""
    return val.split(":", 1)[-1].strip()


def parse_iso_epoch(raw: str | None) -> int | None:
    if not raw:
        return None
    s = raw.strip()
    if not s:
        return None
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        dt = datetime.fromisoformat(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return int(dt.timestamp())
    except ValueError:
        return None


def haversine_m(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    r = 6_371_000.0
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.atan2(math.sqrt(a), math.sqrt(1 - a))


def valid_spain_coord(lat: float, lon: float) -> bool:
    return LAT_MIN <= lat <= LAT_MAX and LON_MIN <= lon <= LON_MAX


def parse_point_coords(container: etree._Element | None) -> tuple[float, float] | None:
    if container is None:
        return None
    lat_s: str | None = None
    lon_s: str | None = None
    for el in container.iter():
        ln = local_name(el)
        if ln == "latitude" and el.text and lat_s is None:
            lat_s = el.text.strip()
        elif ln == "longitude" and el.text and lon_s is None:
            lon_s = el.text.strip()
        if lat_s is not None and lon_s is not None:
            break
    if lat_s is None or lon_s is None:
        return None
    try:
        lat, lon = float(lat_s), float(lon_s)
    except ValueError:
        return None
    if not valid_spain_coord(lat, lon):
        return None
    return (round(lat, 6), round(lon, 6))


def extract_location(rec: etree._Element) -> dict[str, Any] | None:
    loc_root = next(
        (c for c in rec if local_name(c) in ("locationReference", "groupOfLocations")),
        None,
    )
    if loc_root is None:
        return None

    from_pt: tuple[float, float] | None = None
    to_pt: tuple[float, float] | None = None
    single_pt: tuple[float, float] | None = None
    tpeg_dir: str | None = None
    dir_road: str | None = None
    dir_rel: str | None = None
    road_number: str | None = None
    road_name: str | None = None
    link_name: str | None = None

    for el in loc_root.iter():
        ln = local_name(el)
        txt = (el.text or "").strip()

        if ln == "from" and from_pt is None:
            from_pt = parse_point_coords(el)
        elif ln == "to" and to_pt is None:
            to_pt = parse_point_coords(el)
        elif ln == "point" and single_pt is None:
            single_pt = parse_point_coords(el)
        elif ln == "tpegDirection" and txt and tpeg_dir is None:
            tpeg_dir = txt
        elif ln == "tpegDirectionRoad" and txt and dir_road is None:
            dir_road = txt.lower()
        elif ln == "directionRelative" and txt and dir_rel is None:
            dir_rel = txt.lower()
        elif ln == "roadNumber" and txt and road_number is None:
            road_number = txt
        elif ln == "roadName" and road_name is None:
            if txt:
                road_name = txt
            else:
                val = next(
                    (v.text.strip() for v in el.iter() if local_name(v) == "value" and v.text and v.text.strip()),
                    None,
                )
                if val:
                    road_name = val
        elif ln == "name" and link_name is None:
            dtype = next((c.text.strip() for c in el if local_name(c) == "tpegDescriptorType" and c.text), "")
            if dtype == "linkName":
                val = next(
                    (v.text.strip() for v in el.iter() if local_name(v) == "value" and v.text and v.text.strip()),
                    None,
                )
                if val:
                    link_name = val

    start = from_pt or single_pt or to_pt
    if start is None:
        start = parse_point_coords(loc_root)
    if start is None:
        return None

    end: tuple[float, float] | None = None
    if from_pt is not None and to_pt is not None:
        if haversine_m(from_pt[0], from_pt[1], to_pt[0], to_pt[1]) > 20.0:
            end = to_pt

    raw_dir = dir_road or dir_rel
    if tpeg_dir == "bothWays" or raw_dir == "both":
        direction = "BOTH"
    elif raw_dir == "positive":
        direction = "POS"
    elif raw_dir == "negative":
        direction = "NEG"
    else:
        direction = "BOTH"

    bearing = COMPASS_BEARING.get(tpeg_dir or "")
    road = (road_number or road_name or link_name or "").strip()

    out: dict[str, Any] = {
        "lat": start[0],
        "lon": start[1],
        "dir": direction,
    }
    if end is not None:
        out["eLat"] = end[0]
        out["eLon"] = end[1]
    if bearing is not None:
        out["bearing"] = bearing
    if road:
        out["road"] = road
    return out


def classify_record(
    rec: etree._Element,
    parent_severity: str,
) -> tuple[str, str, bool] | None:
    """Returns (type, severity, is_v16) or None if record should be ignored."""
    xtype = strip_ns_prefix(rec.attrib.get(XSI_TYPE))
    creation_ref = ""
    cause_type = ""
    accident_type = ""
    vehicle_obs = ""
    obstruction = ""
    infra_damage = ""
    road_maint = ""
    mgmt_type = ""
    poor_env = ""
    weather_road = ""
    rec_severity = parent_severity

    for el in rec.iter():
        ln = local_name(el)
        txt = (el.text or "").strip()
        if not txt:
            continue
        if ln == "situationRecordCreationReference":
            creation_ref = txt
        elif ln == "causeType":
            cause_type = txt
        elif ln == "accidentType":
            accident_type = txt
        elif ln == "vehicleObstructionType":
            vehicle_obs = txt
        elif ln in ("obstructionType", "generalObstructionType", "environmentalObstructionType"):
            obstruction = txt
        elif ln == "infrastructureDamageType":
            infra_damage = txt
        elif ln == "roadMaintenanceType":
            road_maint = txt
        elif ln in ("roadOrCarriagewayOrLaneManagementType", "networkManagementType"):
            mgmt_type = txt
        elif ln == "poorEnvironmentType":
            poor_env = txt
        elif ln == "weatherRelatedRoadConditionType":
            weather_road = txt
        elif ln == "severity":
            rec_severity = txt

    # 1. Connected V16 beacons (highest safety priority)
    if creation_ref.startswith("V16_"):
        return ("STOPPED_VEHICLE", "CRITICAL", True)

    # 2. Accidents
    if xtype == "Accident" or cause_type == "accident" or accident_type:
        return ("ACCIDENT", "CRITICAL", False)

    # 3. Stopped / broken-down vehicles
    if xtype == "VehicleObstruction" or cause_type == "vehicleObstruction" or vehicle_obs:
        return ("STOPPED_VEHICLE", "CRITICAL", False)

    # 4. Full road or carriageway closures
    if mgmt_type in ("roadClosed", "carriagewayClosures"):
        return ("ROAD_CLOSED", "CRITICAL", False)

    # 5. Obstacles & road surface hazards
    if (
        xtype in ("GeneralObstruction", "NonWeatherRelatedRoadConditions")
        or cause_type in ("obstruction", "infrastructureDamageObstruction")
        or obstruction
        or infra_damage
    ):
        return ("OBSTACLE", "HIGH", False)

    # 6. Adverse weather / winter conditions
    if (
        xtype in ("PoorEnvironmentConditions", "WinterDrivingManagement")
        or cause_type == "poorEnvironment"
        or poor_env
        or weather_road
    ):
        sev = "HIGH" if rec_severity in ("highest", "high") else "MEDIUM"
        return ("WEATHER", sev, False)

    # 7. Roadworks & partial lane closures
    if (
        xtype in ("MaintenanceWorks", "ConstructionWorks")
        or cause_type == "roadMaintenance"
        or road_maint
        or mgmt_type in (
            "laneClosures",
            "laneOrCarriagewayClosed",
            "singleAlternateLineTraffic",
            "newRoadworksLayout",
            "doNotUseSpecifiedLanesOrCarriageways",
        )
    ):
        return ("ROADWORKS", "MEDIUM", False)

    # Skip AbnormalTraffic/congestion (covered by Mapbox), SpeedManagement, Activities, etc.
    return None


def deduplicate(items: list[dict[str, Any]]) -> list[dict[str, Any]]:
    ordered = sorted(
        items,
        key=lambda x: (-SEV_RANK.get(x["sev"], 0), -int(bool(x.get("v16"))), x["id"]),
    )
    seen: set[tuple[Any, ...]] = set()
    out: list[dict[str, Any]] = []
    for item in ordered:
        key = (
            item["src"],
            item["type"],
            round(item["lat"], 4),
            round(item["lon"], 4),
            round(item["eLat"], 4) if "eLat" in item else None,
            round(item["eLon"], 4) if "eLon" in item else None,
            item["dir"],
        )
        if key in seen:
            continue
        seen.add(key)
        out.append(item)
    return out


def parse_feed(source: str, xml_bytes: bytes, now_ts: int) -> list[dict[str, Any]]:
    root = etree.fromstring(xml_bytes)
    results: list[dict[str, Any]] = []
    seen_ids: set[str] = set()

    for rec in root.iter():
        if local_name(rec) != "situationRecord":
            continue

        validity_status = ""
        start_ts: int | None = None
        end_ts: int | None = None
        for el in rec:
            if local_name(el) == "validity":
                for v in el.iter():
                    ln = local_name(v)
                    txt = (v.text or "").strip()
                    if ln == "validityStatus" and txt:
                        validity_status = txt
                    elif ln == "overallStartTime" and txt and start_ts is None:
                        start_ts = parse_iso_epoch(txt)
                    elif ln == "overallEndTime" and txt and end_ts is None:
                        end_ts = parse_iso_epoch(txt)
                break

        if validity_status and validity_status not in ("active", "definedByValidityTimeSpec"):
            continue
        if end_ts is not None and end_ts < now_ts:
            continue

        parent_sev = ""
        parent = rec.getparent()
        if parent is not None:
            for pch in parent:
                if local_name(pch) == "overallSeverity" and pch.text:
                    parent_sev = pch.text.strip()
                    break

        classified = classify_record(rec, parent_sev)
        if classified is None:
            continue
        inc_type, severity, is_v16 = classified

        loc = extract_location(rec)
        if loc is None:
            continue

        raw_id = (rec.attrib.get("id") or "").strip()
        if not raw_id:
            continue
        full_id = f"{source}:{raw_id}"
        if full_id in seen_ids:
            continue
        seen_ids.add(full_id)

        item: dict[str, Any] = {
            "id": full_id,
            "src": source,
            "type": inc_type,
            "sev": severity,
        }
        if is_v16:
            item["v16"] = True
        item.update(loc)
        if start_ts is not None:
            item["startedAt"] = start_ts
        if end_ts is not None and end_ts > now_ts:
            item["expiresAt"] = end_ts
        results.append(item)

    return deduplicate(results)


def empty_history() -> dict[str, Any]:
    return {
        "schemaVersion": 1,
        "country": "ES",
        "updatedAt": 0,
        "sampleIntervalSec": HISTORY_SAMPLE_SEC,
        "retentionSec": HISTORY_RETENTION_SEC,
        "samples": [],
        "events": [],
        "sourceStates": {},
    }


def is_critical_incident(item: dict[str, Any]) -> bool:
    return bool(item.get("v16")) or item.get("type") in (
        "ACCIDENT",
        "ROAD_CLOSED",
        "STOPPED_VEHICLE",
        "OBSTACLE",
    )


class IncidentWorker:
    def __init__(self, dry_run: bool = False) -> None:
        self.dry_run = dry_run
        self.session = requests.Session()
        self.session.headers.update({"User-Agent": USER_AGENT})

        self.source_cache: dict[str, tuple[int, list[dict[str, Any]]]] = {}
        self.last_incidents_hash: str | None = None
        self.last_upload_ts: int = 0

        self.s3 = None
        self.bucket = os.environ.get("R2_BUCKET", "nialva-data")
        self.object_key = os.environ.get("R2_OBJECT_KEY", "pacenav/incidents/v1/es.json.gz")
        self.history_key = os.environ.get("R2_HISTORY_KEY", "pacenav/incidents/v1/history_es.json.gz")
        default_history_file = os.path.join(
            os.path.dirname(os.path.abspath(__file__)),
            "history_es.json",
        )
        self.history_file = os.environ.get("HISTORY_STATE_FILE", default_history_file)

        if not dry_run:
            endpoint = os.environ.get("R2_ENDPOINT", "").strip()
            access_key = os.environ.get("R2_ACCESS_KEY_ID", "").strip()
            secret_key = os.environ.get("R2_SECRET_ACCESS_KEY", "").strip()
            if not (endpoint and access_key and secret_key):
                raise RuntimeError("Missing R2_ENDPOINT, R2_ACCESS_KEY_ID or R2_SECRET_ACCESS_KEY")
            self.s3 = boto3.client(
                "s3",
                endpoint_url=endpoint,
                aws_access_key_id=access_key,
                aws_secret_access_key=secret_key,
                region_name="auto",
            )

        self.history = self._load_history()
        self.last_history_sample_ts = (
            self.history["samples"][-1]["t"] if self.history.get("samples") else 0
        )

    def _load_history(self) -> dict[str, Any]:
        for path in (self.history_file, "/tmp/pacenav_history_es.json"):
            if os.path.isfile(path):
                try:
                    with open(path, "r", encoding="utf-8") as fh:
                        data = json.load(fh)
                    if isinstance(data, dict) and isinstance(data.get("samples"), list):
                        data.setdefault("events", [])
                        data.setdefault("sourceStates", {})
                        log.info(
                            "Loaded local history from %s (%d samples, %d events)",
                            path,
                            len(data["samples"]),
                            len(data["events"]),
                        )
                        return data
                except Exception as exc:
                    log.warning("Failed reading local history %s: %s", path, exc)

        if not self.dry_run and self.s3 is not None:
            try:
                obj = self.s3.get_object(Bucket=self.bucket, Key=self.history_key)
                raw = gzip.decompress(obj["Body"].read())
                data = json.loads(raw.decode("utf-8"))
                if isinstance(data, dict) and isinstance(data.get("samples"), list):
                    data.setdefault("events", [])
                    data.setdefault("sourceStates", {})
                    log.info(
                        "Bootstrapped history from R2 (%d samples, %d events)",
                        len(data["samples"]),
                        len(data["events"]),
                    )
                    return data
            except Exception as exc:
                log.info("Starting fresh history (no existing R2 history: %s)", exc)

        return empty_history()

    def _save_history_local(self) -> None:
        if self.dry_run:
            return
        payload = json.dumps(self.history, separators=(",", ":"), ensure_ascii=False)
        for path in (self.history_file, "/tmp/pacenav_history_es.json"):
            tmp_path = f"{path}.tmp"
            try:
                with open(tmp_path, "w", encoding="utf-8") as fh:
                    fh.write(payload)
                os.replace(tmp_path, path)
                return
            except OSError as exc:
                log.warning("Could not persist history to %s: %s", path, exc)

    def _append_event(self, event: dict[str, Any]) -> None:
        events: list[dict[str, Any]] = self.history.setdefault("events", [])
        events.append(event)
        cutoff = int(time.time()) - HISTORY_EVENTS_RETENTION_SEC
        events[:] = [e for e in events if e.get("t", 0) >= cutoff][-HISTORY_MAX_EVENTS:]

    def _record_and_maybe_upload_history(
        self,
        now_ts: int,
        all_incidents: list[dict[str, Any]],
        sources_meta: dict[str, Any],
        source_diag: dict[str, tuple[str, str]],
        force_sample: bool = False,
    ) -> None:
        samples: list[dict[str, Any]] = self.history.setdefault("samples", [])
        source_states: dict[str, dict[str, Any]] = self.history.setdefault("sourceStates", {})
        events_changed = False

        # Detect downtime gap in the worker itself (e.g. RPi power loss / reboot / network cut)
        prev_sample_t = samples[-1]["t"] if samples else 0
        if prev_sample_t and (now_ts - prev_sample_t) > GAP_EVENT_THRESHOLD_SEC:
            gap_sec = now_ts - prev_sample_t
            self._append_event({
                "t": prev_sample_t + DEFAULT_INTERVAL_SEC,
                "src": "WORKER",
                "kind": "DOWN",
                "msg": f"Sin publicaciones desde {datetime.fromtimestamp(prev_sample_t, tz=timezone.utc).strftime('%Y-%m-%d %H:%M UTC')}",
            })
            self._append_event({
                "t": now_ts,
                "src": "WORKER",
                "kind": "UP",
                "durationSec": gap_sec,
                "msg": "Worker reanudado tras corte",
            })
            events_changed = True
            log.warning("Detected worker gap of %ds since %d", gap_sec, prev_sample_t)

        # Detect per-source state transitions (OK / DEGRADED / DOWN)
        for src, (new_state, detail_msg) in source_diag.items():
            prev_entry = source_states.get(src)
            prev_state = prev_entry.get("state") if isinstance(prev_entry, dict) else None
            since_ts = prev_entry.get("since", now_ts) if isinstance(prev_entry, dict) else now_ts

            if prev_state is None:
                if new_state != "OK":
                    self._append_event({
                        "t": now_ts,
                        "src": src,
                        "kind": new_state,
                        "msg": detail_msg[:180],
                    })
                    events_changed = True
                source_states[src] = {"state": new_state, "since": now_ts}
            elif new_state != prev_state:
                if new_state == "OK":
                    self._append_event({
                        "t": now_ts,
                        "src": src,
                        "kind": "UP",
                        "durationSec": max(0, now_ts - since_ts),
                        "msg": detail_msg[:180],
                    })
                    source_states[src] = {"state": "OK", "since": now_ts}
                else:
                    self._append_event({
                        "t": now_ts,
                        "src": src,
                        "kind": new_state,
                        "msg": detail_msg[:180],
                    })
                    keep_since = since_ts if prev_state != "OK" else now_ts
                    source_states[src] = {"state": new_state, "since": keep_since}
                events_changed = True

        sample_due = (
            force_sample
            or not samples
            or (now_ts - self.last_history_sample_ts) >= HISTORY_SAMPLE_SEC
        )
        if not sample_due and not events_changed:
            return

        if sample_due:
            by_type = {t: 0 for t in INCIDENT_TYPES}
            v16_count = 0
            crit_count = 0
            for item in all_incidents:
                itype = item["type"]
                if itype in by_type:
                    by_type[itype] += 1
                if item.get("v16"):
                    v16_count += 1
                if is_critical_incident(item):
                    crit_count += 1

            src_summary: dict[str, Any] = {}
            for src in FEEDS:
                meta = sources_meta.get(src, {})
                diag_state = source_diag.get(src, ("DOWN", ""))[0]
                code = 1 if diag_state == "OK" else (2 if diag_state == "DEGRADED" else 0)
                src_summary[src] = {
                    "s": code,
                    "c": meta.get("count", 0),
                    "v16": meta.get("v16", 0),
                }

            samples.append({
                "t": now_ts,
                "total": len(all_incidents),
                "crit": crit_count,
                "v16": v16_count,
                "types": by_type,
                "sources": src_summary,
            })
            cutoff = now_ts - HISTORY_RETENTION_SEC
            samples[:] = [s for s in samples if s.get("t", 0) >= cutoff]
            self.last_history_sample_ts = now_ts

        self.history["updatedAt"] = now_ts
        self.history["sampleIntervalSec"] = HISTORY_SAMPLE_SEC
        self.history["retentionSec"] = HISTORY_RETENTION_SEC

        if self.dry_run:
            return

        self._save_history_local()
        assert self.s3 is not None
        raw_hist = json.dumps(self.history, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
        gz_hist = gzip.compress(raw_hist, compresslevel=6)
        self.s3.put_object(
            Bucket=self.bucket,
            Key=self.history_key,
            Body=gz_hist,
            ContentType="application/gzip",
            CacheControl="public, max-age=60",
        )
        log.info(
            "Uploaded s3://%s/%s (%d bytes | samples=%d | events=%d)",
            self.bucket,
            self.history_key,
            len(gz_hist),
            len(samples),
            len(self.history.get("events", [])),
        )

    def run_cycle(self, heartbeat_sec: int = DEFAULT_HEARTBEAT_SEC, force_history: bool = False) -> None:
        t0 = time.monotonic()
        now_ts = int(time.time())
        sources_meta: dict[str, Any] = {}
        source_diag: dict[str, tuple[str, str]] = {}
        all_incidents: list[dict[str, Any]] = []
        any_ok = False

        for src, url in FEEDS.items():
            try:
                resp = self.session.get(url, timeout=25)
                resp.raise_for_status()
                items = parse_feed(src, resp.content, now_ts)
                self.source_cache[src] = (now_ts, items)
                any_ok = True
                sources_meta[src] = {
                    "ok": True,
                    "fetchedAt": now_ts,
                    "count": len(items),
                    "v16": sum(1 for x in items if x.get("v16")),
                }
                source_diag[src] = ("OK", f"Recuperado ({len(items)} incidencias)")
                all_incidents.extend(items)
            except Exception as exc:
                log.warning("Feed %s failed: %s", src, exc)
                err_txt = str(exc)
                cached = self.source_cache.get(src)
                if cached and (now_ts - cached[0]) <= SOURCE_STALE_FALLBACK_SEC:
                    cached_ts, cached_items = cached
                    fresh_items = [
                        x for x in cached_items
                        if x.get("expiresAt") is None or x["expiresAt"] > now_ts
                    ]
                    sources_meta[src] = {
                        "ok": False,
                        "stale": True,
                        "fetchedAt": cached_ts,
                        "count": len(fresh_items),
                        "v16": sum(1 for x in fresh_items if x.get("v16")),
                    }
                    source_diag[src] = ("DEGRADED", f"Usando caché por error: {err_txt}")
                    all_incidents.extend(fresh_items)
                else:
                    sources_meta[src] = {"ok": False, "count": 0, "v16": 0}
                    source_diag[src] = ("DOWN", f"Caído sin caché: {err_txt}")

        if not any_ok and not all_incidents:
            log.error("All feeds failed and no fresh cache available; skipping snapshot upload (updating history)")
            self._record_and_maybe_upload_history(
                now_ts=now_ts,
                all_incidents=[],
                sources_meta=sources_meta,
                source_diag=source_diag,
                force_sample=force_history,
            )
            return

        all_incidents.sort(key=lambda x: x["id"])

        canonical = json.dumps(all_incidents, separators=(",", ":"), ensure_ascii=False)
        inc_hash = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

        payload = {
            "schemaVersion": 1,
            "country": "ES",
            "generatedAt": now_ts,
            "ttlSec": DEFAULT_TTL_SEC,
            "sources": sources_meta,
            "incidents": all_incidents,
        }
        raw_bytes = json.dumps(payload, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
        gz_bytes = gzip.compress(raw_bytes, compresslevel=6)

        by_type: dict[str, int] = {}
        for x in all_incidents:
            by_type[x["type"]] = by_type.get(x["type"], 0) + 1

        elapsed = time.monotonic() - t0
        log.info(
            "Cycle done in %.2fs | total=%d (types=%s) | json=%.1f KB -> gz=%.1f KB",
            elapsed,
            len(all_incidents),
            by_type,
            len(raw_bytes) / 1024,
            len(gz_bytes) / 1024,
        )

        if self.dry_run:
            sample = all_incidents[:3]
            log.info("Dry-run sample: %s", json.dumps(sample, ensure_ascii=False, indent=2))
            return

        changed = inc_hash != self.last_incidents_hash
        heartbeat_due = (now_ts - self.last_upload_ts) >= heartbeat_sec
        if changed or heartbeat_due:
            assert self.s3 is not None
            self.s3.put_object(
                Bucket=self.bucket,
                Key=self.object_key,
                Body=gz_bytes,
                ContentType="application/gzip",
                CacheControl="public, max-age=60",
            )
            self.last_incidents_hash = inc_hash
            self.last_upload_ts = now_ts
            log.info(
                "Uploaded s3://%s/%s (%d bytes, reason=%s)",
                self.bucket,
                self.object_key,
                len(gz_bytes),
                "changed" if changed else "heartbeat",
            )
        else:
            log.info("No changes and heartbeat not due; skipping R2 PUT")

        self._record_and_maybe_upload_history(
            now_ts=now_ts,
            all_incidents=all_incidents,
            sources_meta=sources_meta,
            source_diag=source_diag,
            force_sample=force_history,
        )


def main() -> int:
    parser = argparse.ArgumentParser(description="PaceNav Spain live incidents worker")
    parser.add_argument("--dry-run", action="store_true", help="Fetch and parse without uploading to R2")
    parser.add_argument("--once", action="store_true", help="Run a single cycle and exit")
    parser.add_argument("--interval", type=int, default=DEFAULT_INTERVAL_SEC, help="Loop interval in seconds")
    parser.add_argument("--heartbeat", type=int, default=DEFAULT_HEARTBEAT_SEC, help="Max seconds between R2 uploads")
    args = parser.parse_args()

    worker = IncidentWorker(dry_run=args.dry_run)

    if args.once or args.dry_run:
        worker.run_cycle(heartbeat_sec=args.heartbeat, force_history=True)
        return 0

    running = True

    def handle_stop(signum: int, _frame: Any) -> None:
        nonlocal running
        log.info("Received signal %d, stopping...", signum)
        running = False

    signal.signal(signal.SIGTERM, handle_stop)
    signal.signal(signal.SIGINT, handle_stop)

    log.info("Starting daemon loop (interval=%ds, heartbeat=%ds)", args.interval, args.heartbeat)
    while running:
        cycle_start = time.monotonic()
        try:
            worker.run_cycle(heartbeat_sec=args.heartbeat)
        except Exception:
            log.exception("Unhandled error in worker cycle")
        sleep_s = max(5.0, args.interval - (time.monotonic() - cycle_start))
        deadline = time.monotonic() + sleep_s
        while running and time.monotonic() < deadline:
            time.sleep(min(1.0, deadline - time.monotonic()))
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""The job list, the in-progress list and claims-public.json.gz, small and valid as the picker checks them, for the
tests of the contributor commands that read them (`autoform task claim|release`, `autoform board status`,
`autoform review`)."""

from __future__ import annotations

import gzip
import json
from datetime import datetime, timedelta, timezone
from pathlib import Path

#: The moment the lists are written for; tests that print an age stop their command's clock there.
NOW = datetime.now(timezone.utc).replace(microsecond=0)
T1, T2, T3, T4 = (f"af_{n:024x}" for n in (1, 2, 3, 4))
# A node id may hold a comma, and another node's id may be the part before it.
NODE, NODE2, COMMA_NODE = "Algebra/rings/noetherian", "Combinatorics/graphs/turan", "Combinatorics/graphs/turan, extremal"
TASKS = [{"id": T1, "node": "Algebra/groups/sylow", "phase": "statement", "lean": ["Sylow.exists"]},
         {"id": T2, "node": "Algebra/groups/cauchy", "phase": "statement", "lean": ["Cauchy.exists"]},
         {"id": T3, "node": "Algebra/groups/sylow", "phase": "proof", "lean": ["Sylow.exists"]},
         {"id": T4, "node": "Algebra/groups/lagrange", "phase": "statement", "lean": ["Lagrange.card"]}]


class Frozen(datetime):
    """A clock stopped at NOW."""

    @classmethod
    def now(cls, tz=None):
        return NOW if tz else NOW.replace(tzinfo=None)


def ago(**delta: float) -> str:
    return (NOW - timedelta(**delta)).strftime("%Y-%m-%dT%H:%M:%SZ")


def row(pr: int, stage: str = "in-work", author: str = "alice", tasks: tuple = (), nodes: tuple = (),
        **fields: object) -> dict:
    """An open pull request's row, opened two days ago and in *stage* for *pr* hours, claiming *tasks* and *nodes*, and
    read when the list was, ten minutes ago."""
    return {"pr": pr, "author": author, "draft": stage == "in-work", "head": f"{pr:040x}", "created": ago(days=2),
            "since": ago(hours=pr), "pushed": ago(days=1), "claims": {"tasks": list(tasks), "nodes": list(nodes)},
            "stage": stage, "waiting_on": [author] if stage in ("in-work", "awaiting-author") else [], "review": None,
            "lapsed": False, "author_acted": ago(days=1), "takeover": False, "taken_over_by": None,
            "verified_at": ago(minutes=10), **fields}


def write(folder: Path, rows: list[dict] = (), merged: list[dict] = (), public: dict | None = None,
          **header: object) -> Path:
    """*folder*, holding tasks.json.gz (TASKS, and the graph nodes NODE, NODE2 and COMMA_NODE), in-progress.json.gz,
    built ten minutes ago with *rows*, *merged* and the *header* fields given, and claims-public.json.gz, listing
    *public*."""
    tasks = {"schema": "atlas-work-tasks/v1", "commit": "c" * 40, "commit_date": ago(hours=2), "built_at": ago(hours=1),
             "tasks": TASKS, "nodes": [{"id": NODE}, {"id": NODE2}, {"id": COMMA_NODE}]}
    progress = {"schema": "atlas-in-progress/v1", "indexed_through": ago(minutes=10), "built_at": ago(minutes=9),
                "tasks_commit": "c" * 40, "cursor": None, "rows": list(rows), "merged": list(merged), **header}
    claims = {"schema": "atlas-public-claims/v1", "generated_at": ago(minutes=5), "claimed_ids": public or {}}
    folder.mkdir(parents=True, exist_ok=True)
    for name, data in (("tasks.json.gz", tasks), ("in-progress.json.gz", progress), ("claims-public.json.gz", claims)):
        (folder / name).write_bytes(gzip.compress(json.dumps(data).encode()))
    return folder

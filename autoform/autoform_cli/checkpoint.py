"""Optional progress reports for unfinished articles, outside the working tree.

Use an idle, trusted checkout and a private directory under the caller's exclusive control (POSIX).
Keep the current assignment and digest separately from the report and back up the Git objects too.
A report is untrusted text, not evidence of ownership, a proof result or permission to resume work.
"""

from __future__ import annotations

import json
import os
import re
import stat
from dataclasses import asdict, dataclass
from hashlib import sha256
from pathlib import Path

from ._fs import atomic_write
from ._repository import git, repository_top_level, run_git
from .work import work_context

_LIMIT = 16 * 1024
# A backstop for common token and key formats, not a substitute for keeping secrets out of reports.
_CREDENTIAL = re.compile(
    r"gh[oprsu]_[A-Za-z0-9]{30,}|github_pat_\w{20,}|glpat-[\w-]{20,}|xox[abprs]-[\w-]{10,}"
    r"|sk-[\w-]{20,}|(?:AKIA|ASIA)[A-Z0-9]{16}|AIza[\w-]{35}|-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----"
    r"|(?i:bearer\s+[\w./+=-]{16,})"
)


@dataclass(frozen=True, slots=True)
class Assignment:
    """Expected task, work context revisions and full Git IDs, supplied independently at each call."""

    task: str
    article_id: str
    phase: str
    article_revision: str
    source_revision: str
    base: str
    head: str


@dataclass(frozen=True, slots=True)
class Summary:
    """Short observations, with repository-relative evidence references rather than logs."""

    acceptance: str
    completed: str
    failed_approaches: str
    remaining: str
    evidence: str


def _json(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def _snapshot(repo: Path, pins: Assignment, report: Summary) -> bytes:
    if type(report) is not Summary or type(pins) is not Assignment:
        raise ValueError("expected an assignment and a summary")
    fields = asdict(report)
    if not all(isinstance(v, str) and v.strip() for v in (*fields.values(), *asdict(pins).values())):
        raise ValueError("incomplete assignment or summary")
    # Check the original strings: JSON can escape whitespace next to a token.
    if any(_CREDENTIAL.search(text) for text in fields.values()):
        raise ValueError("possible credential in report")
    if not all(re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", ref) for ref in (pins.base, pins.head)):
        raise ValueError("expected full commit IDs")
    if git(repo, "rev-parse", "HEAD") != pins.head:
        raise ValueError("unexpected head")
    if git(repo, "merge-base", pins.base, pins.head) != pins.base:
        raise ValueError("unexpected base")
    status = run_git(repo, "-c", "core.fsmonitor=false", "status", "--porcelain", "-uall", "--ignore-submodules=none")
    # An unreadable untracked directory can produce only a warning, with exit status zero.
    if status.returncode or status.stdout or status.stderr:
        raise ValueError("dirty or unreadable checkout")
    revision, item = work_context(repo / "graph", pins.article_id)
    if (revision != pins.source_revision or item.article_id != pins.article_id
            or item.article_revision != pins.article_revision or item.phase != pins.phase
            or not item.ready or item.blockers):
        raise ValueError("assignment no longer matches the graph")
    binding = sha256(_json([asdict(pins), item.as_dict()])).hexdigest()
    data = _json({"version": 1, "binding": binding, "summary": fields})
    if len(data) > _LIMIT:
        raise ValueError("checkpoint exceeds 16 KiB")
    return data


def _store(root: Path, repo: Path) -> Path:
    info = root.lstat()
    if os.name != "posix" or not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o077:
        raise ValueError("expected a private directory")
    directory, checkout = root.resolve(), repo.resolve()
    if repository_top_level(checkout) != checkout:
        raise ValueError("expected the checkout root")
    common = run_git(checkout, "rev-parse", "--path-format=absolute", "--git-common-dir")
    if common.returncode or not common.stdout:
        raise ValueError("cannot locate Git metadata")
    metadata = Path(os.fsdecode(common.stdout.removesuffix(b"\n")))
    # A different spelling can name the same directory on a case-insensitive volume.
    for parent in (directory, *directory.parents):
        if parent.samefile(checkout) or parent.samefile(metadata):
            raise ValueError("keep checkpoints outside the checkout and its Git metadata")
    return directory


def save(root: Path, repo: Path, pins: Assignment, report: Summary) -> str:
    """Save after the writer stops. Return the digest naming the file in the existing private directory."""
    directory = _store(root, repo)
    data = _snapshot(repo, pins, report)
    ref = sha256(data).hexdigest()
    atomic_write(directory / f"{ref}.json", data, mode=0o600)
    return ref


def load(root: Path, repo: Path, pins: Assignment, ref: str) -> Summary:
    """Return only the report, after checking both its bytes and its current context."""
    if not re.fullmatch(r"[a-f0-9]{64}", ref):
        raise ValueError("invalid checkpoint reference")
    path = _store(root, repo) / f"{ref}.json"
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise ValueError("expected a regular file")
        data = stream.read(_LIMIT + 1)
    if len(data) > _LIMIT or sha256(data).hexdigest() != ref:
        raise ValueError("checkpoint integrity check failed")
    try:
        report = Summary(**json.loads(data)["summary"])
    except (KeyError, TypeError) as error:
        raise ValueError("invalid checkpoint report") from error
    if _snapshot(repo, pins, report) != data:
        raise ValueError("checkpoint does not match this assignment")
    return report

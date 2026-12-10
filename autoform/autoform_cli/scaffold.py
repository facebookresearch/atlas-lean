"""Write a blueprint vault deterministically instead of describing one.

Setup used to instruct an agent, in prose, to create ``blueprint/`` with a
landing page, ``roadmap/``, ``coverage/``, and ``sources/``, and to imitate the
bundled example. Agents improvise: a real project came back with chapter pages
as siblings of their directories rather than as ``<chapter>/README.md``, which
parses cleanly and publishes a book with no chapters at all. The structure is
fixed, so the tool writes it.
"""

from __future__ import annotations

import hashlib
import importlib.metadata
import json
import os
import re
import stat
import unicodedata
from collections import Counter
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from urllib.parse import urlsplit

from ._fs import atomic_write
from ._repository import git, run_git

_TEMPLATES = Path(__file__).resolve().parent / "templates"
_MAX_GITIGNORE_BYTES = 1024 * 1024
_MAX_TEMPLATE_FILE_BYTES = 1024 * 1024
_MAX_SCAFFOLD_SOURCE_BYTES = 1024 * 1024
_MAX_GIT_TREE_LIST_BYTES = 256 * 1024
_MAX_GIT_REMOTE_LIST_BYTES = 64 * 1024
_WINDOWS_STAT_VIEWS = os.name == "nt"

#: Template paths whose leading dot is dropped on disk so packaging tools and
#: ignore rules do not swallow them.
_DOTTED = {
    "gitignore": ".gitignore",
    "blueprint/gitignore": "blueprint/.gitignore",
    "github": ".github",
}

DEFAULT_AUTOFORM_SOURCE = "https://github.com/facebookresearch/autoform-bot.git"
_FULL_SHA = re.compile(r"[0-9a-f]{40}")
_REMOTE_NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*")
_EXACT_TAG_REF = re.compile(r"refs/tags/[A-Za-z0-9][A-Za-z0-9._/-]*")
_SOURCE_HOST = re.compile(
    r"(?:[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?\.)*"
    r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?"
)
_SOURCE_PATH_PART = re.compile(r"[A-Za-z0-9._~-]+")
_GITHUB_SCP_SOURCE = re.compile(
    r"git@github\.com:(?P<path>[A-Za-z0-9._~-]+(?:/[A-Za-z0-9._~-]+)+)"
)
_TEMPLATE_PLACEHOLDER = re.compile(r"\{\{(?P<name>[A-Z][A-Z0-9_]*)\}\}")
#: Every template file, all required. Scaffolding reads these paths, not the
#: folder, so a stray `.DS_Store` or editor backup there never reaches a project.
_TEMPLATE_PATHS = frozenset(
    {
        "README.md",
        "blueprint/README.md",
        "blueprint/coverage/README.md",
        "blueprint/gitignore",
        "blueprint/roadmap/README.md",
        "blueprint/sources/README.md",
        "github/CODEOWNERS.autoform.example",
        "github/autoform_audit.py",
        "github/workflows/autoform-verify.yml",
        "github/workflows/blueprint-pages.yml",
        "gitignore",
        "mkdocs.yml",
        "theme/main.html",
    }
)
#: The generated verify workflow, and the stub `init --no-verify-workflow`
#: writes there instead. `init` keeps a file there with the stub's marker line,
#: even with --force, so a project's choice to turn verification off sticks.
#: The stub lives here, not under templates/, which holds what every project gets.
_VERIFY_WORKFLOW = ".github/workflows/autoform-verify.yml"
#: The marker starts a line of the stub, after any indentation or byte order
#: mark, and a reason may follow it.
_VERIFY_WORKFLOW_MARKER = b"# autoform: verify workflow turned off"
_VERIFY_WORKFLOW_OFF_LINE = re.compile(rb"(?:\xef\xbb\xbf)?\s*" + re.escape(_VERIFY_WORKFLOW_MARKER) + rb"(?![\w-])")
_VERIFY_WORKFLOW_STUB = _VERIFY_WORKFLOW_MARKER + b"""
# `autoform init --no-verify-workflow` wrote this in place of the generated
# verify workflow, which builds and audits the Lean project. `autoform init`,
# with or without --force, keeps a file here that carries the line above;
# delete this file and run `autoform init` to get the verify workflow back.
# It keeps the verify workflow's name, triggers and jobs, so anything that waits
# on "autoform verify", such as a required check or the Pages deploy, still runs:
# the site then publishes commits that nothing built or audited.

name: autoform verify

on:
  pull_request:
  push:
    branches: [main]

permissions:
  contents: read

jobs:
  compile:
    name: compile
    runs-on: ubuntu-latest
    steps:
      - name: Report that verification is turned off
        run: >-
          echo "::notice title=autoform verify::Verification is turned off for this
          project (autoform init --no-verify-workflow); nothing was built or audited."
  audit:
    name: build
    needs: compile
    runs-on: ubuntu-latest
    steps:
      - name: Report that the audit is turned off
        run: echo "Verification is turned off for this project; nothing was audited."
"""
#: Where `claude plugin install` records the marketplace each plugin came from.
_PLUGIN_REGISTRY = Path.home() / ".claude" / "plugins" / "known_marketplaces.json"


def _here() -> Path:
    """The Autoform directory this CLI is running out of."""

    return Path(__file__).resolve().parent.parent


def _git(*args: str, root: Path | None = None) -> str | None:
    """Read a value from an Autoform checkout, defaulting to this one."""

    try:
        return git(root or _here(), *args)
    except UnicodeError:
        return None


def _checkout_root(directory: Path) -> Path | None:
    """*directory* if it is itself the root of a Git checkout, otherwise ``None``.

    ``git -C`` searches upwards, so asking an installed copy for "its" origin
    answers with whatever repository happens to enclose it. Autoform installed
    into a project's own virtualenv sits under that project, so the plain
    question pins the project's CI to the project, at the project's HEAD --
    a pin that is both wrong and confidently specific.
    """

    top = _git("rev-parse", "--show-toplevel", root=directory)
    if top is None:
        return None
    return directory if Path(top).resolve() == directory.resolve() else None


def _marketplace_checkout() -> Path | None:
    """The checkout an installed plugin copy was made from, if it is on disk.

    `claude plugin install` copies into
    ``~/.claude/plugins/cache/<marketplace>/<plugin>/<version>`` from a
    marketplace it keeps as a real Git checkout, and records where in
    ``known_marketplaces.json``. That checkout is this code's actual provenance,
    so reading it is not the guess :func:`plugin_pin` refuses to make.

    Returns ``None`` on anything unexpected: not running from a plugin cache, no
    registry, no such marketplace, or a location that is not a checkout of
    Autoform. A wrong answer here is worse than no answer.
    """

    parts = _here().parts
    try:
        cache = len(parts) - 1 - parts[::-1].index("cache")
    except ValueError:
        return None
    if cache + 1 >= len(parts):
        return None
    try:
        registry = json.loads(_PLUGIN_REGISTRY.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    entry = registry.get(parts[cache + 1]) if isinstance(registry, dict) else None
    location = entry.get("installLocation") if isinstance(entry, dict) else None
    if not isinstance(location, str) or not location:
        return None
    checkout = Path(location).expanduser()
    # Insist it is a checkout of *this* project, and is itself the root of one
    # rather than a directory sitting somewhere inside an unrelated repository.
    if not (checkout / "autoform_cli" / "scaffold.py").is_file():
        return None
    return _checkout_root(checkout)


def _normalize_autoform_source(source: str, *, allow_github_scp: bool = False) -> str | None:
    """Return a safe, credential-free HTTPS Git source or ``None``.

    Generated workflows persist this value and pass it to a shell. Keep the
    accepted language deliberately small instead of attempting to quote every
    URL or Git transport syntax. The one non-URL form is GitHub's SCP-style
    origin, which is normalized only when reading local checkout provenance.
    """

    if not source or source != source.strip() or "?" in source or "#" in source:
        return None
    if any(character.isspace() or ord(character) < 32 or ord(character) == 127 for character in source):
        return None
    if allow_github_scp:
        scp = _GITHUB_SCP_SOURCE.fullmatch(source)
        if scp is not None:
            path = scp.group("path")
            source = f"https://github.com/{path if path.endswith('.git') else f'{path}.git'}"
    try:
        parsed = urlsplit(source)
        port = parsed.port
    except ValueError:
        return None
    if (
        parsed.scheme != "https"
        or not parsed.hostname
        or parsed.username is not None
        or parsed.password is not None
        or port is not None
        or parsed.query
        or parsed.fragment
        or parsed.netloc.lower() != parsed.hostname.lower()
        or not _SOURCE_HOST.fullmatch(parsed.hostname)
    ):
        return None
    parts = parsed.path.split("/")
    if (
        len(parts) < 2
        or parts[0]
        or any(part in {"", ".", ".."} for part in parts[1:])
        or any(_SOURCE_PATH_PART.fullmatch(part) is None for part in parts[1:])
        or not parts[-1].endswith(".git")
        or parts[-1] == ".git"
    ):
        return None
    return source


def _git_checkout_clean(root: Path) -> bool:
    """Whether *root* has no tracked or staged changes from ``HEAD``."""

    options = ["--quiet", "--no-ext-diff", "--no-textconv", "HEAD", "--"]
    return all(
        run_git(root, "-c", "core.fsmonitor=false", "diff", *cached, *options).returncode == 0
        for cached in ((), ("--cached",))
    )


def _git_bytes(root: Path, *args: str, limit: int) -> bytes | None:
    """Run a bounded local Git object query."""

    done = run_git(root, *args)
    if done.returncode != 0 or len(done.stdout) > limit:
        return None
    return done.stdout


def _safe_remote_source(root: Path, remote: str) -> str | None:
    source = _git("remote", "get-url", remote, root=root)
    if not source:
        return None
    if not source.endswith(".git"):
        source = f"{source}.git"
    return _normalize_autoform_source(source, allow_github_scp=True)


def _exact_tag_destinations(root: Path, remote: str) -> set[str]:
    """Tags *remote*'s own fetch refspecs write by exact name, glob-free."""

    encoded = _git_bytes(
        root,
        "config",
        "--get-all",
        f"remote.{remote}.fetch",
        limit=_MAX_GIT_REMOTE_LIST_BYTES,
    )
    try:
        refspecs = encoded.decode("utf-8").splitlines() if encoded else []
    except UnicodeError:
        return set()
    destinations = set()
    for refspec in refspecs:
        _, colon, destination = refspec.removeprefix("+").partition(":")
        if colon and _EXACT_TAG_REF.fullmatch(destination):
            destinations.add(destination)
    return destinations


def _remote_contains_ref(root: Path, remote: str, ref: str, tags: set[str]) -> bool:
    """Whether a cached tracking ref for *remote*, or one of *tags*, contains *ref*."""

    prefix = f"refs/remotes/{remote}/"
    contained = _git_bytes(
        root,
        "for-each-ref",
        f"--contains={ref}",
        "--count=1",
        "--format=%(refname)",
        prefix,
        *sorted(tags),
        limit=_MAX_GIT_REMOTE_LIST_BYTES,
    )
    if contained is None:
        return False
    try:
        refs = contained.decode("utf-8").splitlines()
    except UnicodeError:
        return False
    return bool(refs) and all(
        (name.startswith(prefix) and name != prefix) or name in tags for name in refs
    )


def _select_remote_source(root: Path, ref: str) -> str | None:
    """Choose a safe remote whose cached tracking refs or fetched tags contain *ref*.

    Prefer Autoform's canonical source, then conventional ``origin`` and
    ``upstream`` names. Without those, accept only one distinct safe source so
    automatic pinning never guesses between unrelated remotes.
    """

    encoded = _git_bytes(root, "remote", limit=_MAX_GIT_REMOTE_LIST_BYTES)
    if encoded is None:
        return None
    try:
        names = encoded.decode("utf-8").splitlines()
    except UnicodeError:
        return None
    valid = [name for name in names if _REMOTE_NAME.fullmatch(name) is not None]
    # `git clone --depth 1 --branch <tag>` (Claude Code, Muse Code) leaves no
    # refs/remotes/ at all, only the tag and a refspec naming it. Count the tag
    # as evidence for the one remote whose refspec fetches it by exact name; a
    # tag several remotes claim, or one created without such a refspec, counts
    # for none of them. A remote whose name is not read might claim it too, so
    # with one present no tag counts.
    tags = {name: _exact_tag_destinations(root, name) if len(valid) == len(names) else set() for name in valid}
    names = valid
    claimed = Counter(tag for destinations in tags.values() for tag in destinations)
    candidates: dict[str, str] = {}
    for name in names:
        own = {tag for tag in tags[name] if claimed[tag] == 1}
        if not _remote_contains_ref(root, name, ref, own):
            continue
        source = _safe_remote_source(root, name)
        if source is not None:
            candidates[name] = source
    if DEFAULT_AUTOFORM_SOURCE in candidates.values():
        return DEFAULT_AUTOFORM_SOURCE
    for preferred in ("origin", "upstream"):
        if preferred in candidates:
            return candidates[preferred]
    sources = set(candidates.values())
    return sources.pop() if len(sources) == 1 else None


def _committed_scaffold_entries(
    root: Path,
    ref: str,
) -> dict[str, tuple[str, str]]:
    """Return ``path -> (mode, blob id)`` for the pinned scaffold surface."""

    listing = _git_bytes(
        root,
        "ls-tree",
        "-rz",
        "--full-tree",
        ref,
        "--",
        "autoform_cli/scaffold.py",
        *(f"autoform_cli/templates/{relative}" for relative in _TEMPLATE_PATHS),
        limit=_MAX_GIT_TREE_LIST_BYTES,
    )
    if listing is None:
        raise ScaffoldError(["the pinned Autoform tree could not be read safely"])
    entries: dict[str, tuple[str, str]] = {}
    object_length: int | None = None
    for record in listing.split(b"\0"):
        if not record:
            continue
        try:
            metadata, encoded_path = record.split(b"\t", 1)
            mode, kind, object_id = metadata.split(b" ")
            path = encoded_path.decode("utf-8")
            object_name = object_id.decode("ascii")
        except (UnicodeError, ValueError):
            raise ScaffoldError(["the pinned Autoform tree is invalid"]) from None
        if (
            path in entries
            or kind != b"blob"
            or mode not in {b"100644", b"100755"}
            or re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", object_name) is None
            or (object_length is not None and len(object_name) != object_length)
        ):
            raise ScaffoldError(["the pinned Autoform tree is invalid"])
        object_length = len(object_name)
        entries[path] = (mode.decode("ascii"), object_name)
    if "autoform_cli/scaffold.py" not in entries:
        raise ScaffoldError(["the pinned Autoform renderer is missing"])
    return entries


def _git_blob_id(content: bytes, length: int) -> str | None:
    algorithm = {40: "sha1", 64: "sha256"}[length]
    try:
        digest = hashlib.new(algorithm, usedforsecurity=False)
    except ValueError:
        return None
    digest.update(f"blob {len(content)}\0".encode("ascii"))
    digest.update(content)
    return digest.hexdigest()


def _canonical_template_mode(mode: int) -> int:
    """Canonical generated mode for Git's one-bit executable distinction."""

    return 0o755 if mode & 0o111 else 0o644


def _template_surface(
    templates: tuple[tuple[str, bytes, int], ...],
) -> tuple[tuple[str, bytes, int], ...]:
    return tuple(
        (relative, content, _canonical_template_mode(mode))
        for relative, content, mode in templates
    )


def _matches_committed_scaffold(
    committed: dict[str, tuple[str, str]],
    templates: tuple[tuple[str, bytes, int], ...],
    scaffold_source: bytes,
    scaffold_mode: int,
) -> bool:
    """Whether retained bytes and output-affecting modes equal the Git tree."""

    # _committed_scaffold_entries guarantees one hash length and the renderer entry.
    object_length = len(committed["autoform_cli/scaffold.py"][1])
    actual = {
        path: (
            committed.get(path, ("", ""))[0]
            if _WINDOWS_STAT_VIEWS
            else ("100755" if mode & 0o111 else "100644"),
            _git_blob_id(content, object_length),
        )
        for path, content, mode in (
            ("autoform_cli/scaffold.py", scaffold_source, scaffold_mode),
            *(
                (f"autoform_cli/templates/{relative}", content, mode)
                for relative, content, mode in templates
            ),
        )
    }
    return actual == committed


def plugin_pin(
    templates: tuple[tuple[str, bytes, int], ...] | None = None,
) -> tuple[str, str]:
    """The Autoform source and commit generated CI should install, if knowable.

    Read from the Autoform checkout this CLI runs out of, or, when there is none
    because `claude plugin install` copied the directory without its `.git`,
    from the marketplace checkout that copy was made from. Both are records of
    where this code came from rather than assumptions about it, and both must be
    the root of a checkout: a directory that merely sits inside somebody else's
    repository answers questions about that repository.

    Tracked checkout files must be clean, a cached tracking ref or fetched tag
    for the selected remote must contain HEAD, and the committed renderer plus
    template paths, bytes, and executable-bit classifications must match both the retained
    template bytes and any installed plugin copy. Otherwise the source and
    commit do not describe fetchable scaffold behavior, so no pin is returned.
    Every Git identity and tree query ignores local replacement objects.

    Returns empty strings when neither is available. An earlier version fell
    back to `facebookresearch/autoform-bot@main` instead. That commit predates
    `autoform_cli` entirely, so every project scaffolded through the plugin got
    CI that installed a build with no `autoform` command and failed at the first
    step, with nothing in the workflow to explain why. A wrong pin is worse than
    no pin: guessing here is what made the failure silent.
    """

    try:
        retained_templates = _read_templates(_TEMPLATES) if templates is None else templates
    except ScaffoldError:
        return "", ""

    running_root = _here()
    root = _checkout_root(running_root) or _marketplace_checkout()
    ref = _clean_head(root) if root is not None else None
    if root is None or ref is None:
        return "", ""
    source = _select_remote_source(root, ref)
    if source is None:
        return "", ""
    try:
        checkout_templates = _read_templates(root / "autoform_cli" / "templates")
        running_scaffold, running_mode = _read_bounded_regular_file(
            running_root / "autoform_cli" / "scaffold.py",
            limit=_MAX_SCAFFOLD_SOURCE_BYTES,
            label="Autoform scaffold source",
        )
        checkout_scaffold, checkout_mode = _read_bounded_regular_file(
            root / "autoform_cli" / "scaffold.py",
            limit=_MAX_SCAFFOLD_SOURCE_BYTES,
            label="Autoform scaffold source",
        )
        committed = _committed_scaffold_entries(root, ref)
    except ScaffoldError:
        return "", ""
    if (
        _template_surface(retained_templates) != _template_surface(checkout_templates)
        or (running_scaffold, _canonical_template_mode(running_mode))
        != (checkout_scaffold, _canonical_template_mode(checkout_mode))
        or not _matches_committed_scaffold(
            committed,
            checkout_templates,
            checkout_scaffold,
            checkout_mode,
        )
        or _git("rev-parse", "HEAD", root=root) != ref
        or _select_remote_source(root, ref) != source
        or not _git_checkout_clean(root)
    ):
        return "", ""
    return source, ref


def _clean_head(root: Path) -> str | None:
    """The commit checked out at *root*, unless a tracked file differs from it."""

    ref = _git("rev-parse", "HEAD", root=root)
    return ref if ref is not None and _FULL_SHA.fullmatch(ref) and _git_checkout_clean(root) else None


@cache
def autoform_revision() -> tuple[str, str, str]:
    """The running Autoform's version, then the commit and the repository its
    code came from, each empty when nothing records it.

    First the ``direct_url.json`` pip and uv write for an install from Git, as
    generated CI makes, when that install holds the code running, then the
    checkout this CLI runs out of, whose commit counts only while no tracked
    file differs from it, as :func:`plugin_pin` requires. The site publishes
    the repository, so only a credential-free HTTPS source on github.com.
    """

    try:
        distribution = importlib.metadata.distribution("autoform")
    except importlib.metadata.PackageNotFoundError:
        distribution = None
    version = distribution.version if distribution is not None else ""
    try:
        recorded = json.loads((distribution.read_text("direct_url.json") if distribution else None) or "null")
    except (ValueError, RecursionError):
        recorded = None
    vcs = recorded.get("vcs_info") if isinstance(recorded, dict) else None
    commit = vcs.get("commit_id") if isinstance(vcs, dict) and vcs.get("vcs") == "git" else None
    # Code run from another tree, through PYTHONPATH, is not this install's.
    if (
        isinstance(commit, str)
        and _FULL_SHA.fullmatch(commit.lower())
        and distribution is not None
        and Path(distribution.locate_file(f"{__package__}/scaffold.py")).resolve() == Path(__file__).resolve()
    ):
        url = recorded.get("url")
        url = f"{url}.git" if isinstance(url, str) and not url.endswith(".git") else url
        return version, commit.lower(), _github_source(_normalize_autoform_source(url) if isinstance(url, str) else None)
    root = _checkout_root(_here())
    ref = _clean_head(root) if root is not None else None
    if root is None or ref is None:
        return version, "", ""
    return version, ref, _github_source(_select_remote_source(root, ref))


def _github_source(source: str | None) -> str:
    """*source* if github.com serves it, else empty: a mirror's host is not the site's to publish."""

    return source if source is not None and urlsplit(source).hostname == "github.com" else ""


def _checkout_pin(templates: tuple[tuple[str, bytes, int], ...]) -> tuple[str, str]:
    """`plugin_pin` reduced to a safe source and lowercase commit, else the default source and no commit."""

    pinned_source, pinned_ref = plugin_pin(templates)
    safe_source = _normalize_autoform_source(pinned_source, allow_github_scp=True)
    if safe_source is None or not _FULL_SHA.fullmatch(pinned_ref.lower()):
        return DEFAULT_AUTOFORM_SOURCE, ""
    return safe_source, pinned_ref.lower()


class ScaffoldError(ValueError):
    """The project could not be scaffolded safely."""

    def __init__(self, issues: list[str] | tuple[str, ...]) -> None:
        self.issues = tuple(issues)
        super().__init__("; ".join(self.issues))


@dataclass(frozen=True, slots=True)
class ScaffoldResult:
    """What a scaffold run wrote, and what it left alone."""

    project: str
    written: tuple[str, ...]
    skipped: tuple[str, ...]
    unpinned: bool = False
    #: The verify workflow's path when the project has it turned off; not part of the JSON.
    verify_workflow_off: str | None = None

    def as_dict(self) -> dict[str, object]:
        return {
            "project": self.project,
            "written": list(self.written),
            "skipped": list(self.skipped),
            "unpinned": self.unpinned,
        }


@dataclass(frozen=True, slots=True)
class _ScaffoldFile:
    relative: str
    content: bytes
    mode: int


def _destination(relative: str) -> str:
    for template_prefix, real_prefix in _DOTTED.items():
        if relative == template_prefix:
            return real_prefix
        if relative.startswith(f"{template_prefix}/"):
            return real_prefix + relative[len(template_prefix) :]
    return relative


def _yaml_scalar(value: str) -> str:
    """Serialize *value* as a quoted YAML scalar.

    JSON strings are valid YAML double-quoted scalars. Using the standard JSON
    serializer preserves the value while escaping line breaks, tabs, nulls,
    quotes, backslashes, and every other control character that could otherwise
    alter the generated document.
    """
    return json.dumps(value, ensure_ascii=False)


def _render(text: str, substitutions: dict[str, str]) -> str:
    """Substitute tokens from the original template exactly once.

    Replacement values are user-controlled in several templates. A sequential
    series of ``str.replace`` calls can reinterpret token-shaped text inside an
    earlier value, corrupting YAML and Markdown or exposing another generated
    value. A single regex pass never scans replacement content again.
    """

    return _TEMPLATE_PLACEHOLDER.sub(
        lambda match: substitutions.get(match.group("name"), match.group(0)),
        text,
    )


def _node_identity(metadata: os.stat_result) -> tuple[int, ...]:
    return (
        metadata.st_dev,
        metadata.st_ino,
        stat.S_IFMT(metadata.st_mode),
        stat.S_IMODE(metadata.st_mode),
        metadata.st_size,
        metadata.st_mtime_ns,
        metadata.st_ctime_ns,
    )


def _is_link(metadata: os.stat_result) -> bool:
    attributes = getattr(metadata, "st_file_attributes", 0)
    reparse = getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0x400)
    return stat.S_ISLNK(metadata.st_mode) or bool(attributes & reparse)


def _read_at_most(descriptor: int, size: int) -> bytes:
    """Read from *descriptor* until end of file or *size* bytes, whichever is first."""

    chunks: list[bytes] = []
    remaining = size
    while remaining:
        chunk = os.read(descriptor, min(64 * 1024, remaining))
        if not chunk:
            break
        chunks.append(chunk)
        remaining -= len(chunk)
    return b"".join(chunks)


def _read_bounded_regular_file(
    path: Path,
    *,
    limit: int,
    label: str,
) -> tuple[bytes, int]:
    """Read one stable, bounded regular file without following links."""

    descriptor: int | None = None
    try:
        before = os.stat(path, follow_symlinks=False)
        before_identity = _node_identity(before)
        if _is_link(before) or not stat.S_ISREG(before.st_mode):
            raise ScaffoldError([f"the {label} is not a regular non-link file"])
        if before.st_size > limit:
            raise ScaffoldError([f"the {label} exceeds its {limit}-byte limit"])
        flags = (
            os.O_RDONLY
            | getattr(os, "O_CLOEXEC", 0)
            | getattr(os, "O_NONBLOCK", 0)
            | getattr(os, "O_NOFOLLOW", 0)
            | getattr(os, "O_BINARY", 0)
        )
        descriptor = os.open(path, flags)
        opened = os.fstat(descriptor)
        opened_identity = _node_identity(opened)
        if (
            _is_link(opened)
            or not stat.S_ISREG(opened.st_mode)
            or _cross_interface_identity(opened_identity)
            != _cross_interface_identity(before_identity)
        ):
            raise ScaffoldError([f"the {label} changed while it was being read"])

        content = _read_at_most(descriptor, limit + 1)
        after_identity = _node_identity(os.fstat(descriptor))
        named_identity = _node_identity(os.stat(path, follow_symlinks=False))
        if (
            opened_identity != after_identity
            or before_identity != named_identity
            or len(content) > limit
        ):
            message = (
                f"the {label} exceeds its {limit}-byte limit"
                if len(content) > limit
                else f"the {label} changed while it was being read"
            )
            raise ScaffoldError([message])
        return content, stat.S_IMODE(opened.st_mode)
    except ScaffoldError:
        raise
    except (OSError, TypeError, ValueError):
        raise ScaffoldError([f"the {label} could not be read safely"]) from None
    finally:
        if descriptor is not None:
            try:
                os.close(descriptor)
            except OSError:
                pass


def _read_templates(root: Path) -> tuple[tuple[str, bytes, int], ...]:
    """Read each listed template as a bounded regular non-link file."""

    templates: list[tuple[str, bytes, int]] = []
    for relative in sorted(_TEMPLATE_PATHS):
        path = root / relative
        if not os.path.lexists(path):
            raise ScaffoldError(["the Autoform template tree is incomplete"])
        content, mode = _read_bounded_regular_file(
            path,
            limit=_MAX_TEMPLATE_FILE_BYTES,
            label="Autoform template file",
        )
        templates.append((relative, content, mode))
    return tuple(templates)


def _scaffold_plan(
    templates: tuple[tuple[str, bytes, int], ...],
    *,
    title: str,
    repository_url: str,
    autoform_source: str,
    autoform_ref: str,
) -> tuple[tuple[_ScaffoldFile, ...], tuple[str, ...]]:
    """Render *templates* into project files and list the workflows left out.

    `autoform init` and `autoform project new` share this so both write the
    same bytes. Without *autoform_ref* the CI workflows are omitted.
    """

    substitutions = {
        "PROJECT_TITLE_YAML": _yaml_scalar(title),
        "REPO_URL_YAML": _yaml_scalar(repository_url),
        "PROJECT_TITLE": title,
        "REPO_URL": repository_url,
        "AUTOFORM_SOURCE": autoform_source,
        "AUTOFORM_REF": autoform_ref,
        "AUTOFORM_SOURCE_YAML": _yaml_scalar(autoform_source),
        "AUTOFORM_REF_YAML": _yaml_scalar(autoform_ref),
    }
    files: list[_ScaffoldFile] = []
    skipped: list[str] = []
    for relative, template_content, template_mode in templates:
        destination = _destination(relative)
        if (
            not autoform_ref
            and relative.startswith("github/")
            and relative != "github/CODEOWNERS.autoform.example"
        ):
            skipped.append(destination)
            continue
        if Path(relative).suffix in {".js", ".html"} or relative.endswith("gitignore"):
            content = template_content
        else:
            try:
                text = template_content.decode("utf-8")
            except UnicodeError:
                raise ScaffoldError(["the Autoform template tree contains invalid text"]) from None
            content = _render(text, substitutions).encode("utf-8")
        files.append(
            _ScaffoldFile(
                relative=destination,
                content=content,
                mode=_canonical_template_mode(template_mode),
            )
        )
    return tuple(files), tuple(skipped)


def _cross_interface_identity(identity: tuple[int, ...]) -> tuple[int, ...]:
    """Normalize Windows path-stat birth time versus fstat change time."""

    return identity[:-1] if _WINDOWS_STAT_VIEWS else identity


def _read_gitignore_descriptor(
    descriptor: int,
    path: Path,
) -> tuple[bytes, tuple[int, ...]]:
    """Read a stable bounded snapshot from one retained regular file."""

    opened = os.fstat(descriptor)
    if not stat.S_ISREG(opened.st_mode) or _is_link(opened):
        raise ScaffoldError([f"refusing to merge non-regular .gitignore: {path}"])
    if opened.st_nlink != 1:
        raise ScaffoldError([f"refusing to merge hard-linked .gitignore: {path}"])
    if opened.st_size > _MAX_GITIGNORE_BYTES:
        raise ScaffoldError(
            [f"refusing to merge .gitignore larger than {_MAX_GITIGNORE_BYTES} bytes"]
        )
    os.lseek(descriptor, 0, os.SEEK_SET)
    content = _read_at_most(descriptor, _MAX_GITIGNORE_BYTES + 1)
    if len(content) > _MAX_GITIGNORE_BYTES:
        raise ScaffoldError(
            [f"refusing to merge .gitignore larger than {_MAX_GITIGNORE_BYTES} bytes"]
        )
    after = os.fstat(descriptor)
    named = os.stat(path, follow_symlinks=False)
    opened_identity = _node_identity(opened)
    after_identity = _node_identity(after)
    named_identity = _node_identity(named)
    if (
        after.st_nlink != 1
        or named.st_nlink != 1
        or _is_link(named)
        or after_identity != opened_identity
        or _cross_interface_identity(named_identity)
        != _cross_interface_identity(opened_identity)
    ):
        raise ScaffoldError([f".gitignore changed while it was being inspected: {path}"])
    return content, named_identity


def _gitignore_suffix(existing: bytes, required: bytes) -> bytes | None:
    """The missing suffix to append while preserving every authored byte."""

    existing_lines = {line.removesuffix(b"\r") for line in existing.splitlines()}
    missing = [
        line
        for line in required.splitlines()
        if line and line.removesuffix(b"\r") not in existing_lines
    ]
    if not missing:
        return None
    separator = b"" if not existing or existing.endswith((b"\n", b"\r")) else b"\n"
    return separator + b"\n".join(missing) + b"\n"


def _gitignore_identity_matches(
    descriptor: int,
    path: Path,
    expected: tuple[int, ...],
) -> bool:
    try:
        opened = os.fstat(descriptor)
        named = os.stat(path, follow_symlinks=False)
    except OSError:
        return False
    return (
        stat.S_ISREG(opened.st_mode)
        and stat.S_ISREG(named.st_mode)
        and not _is_link(opened)
        and not _is_link(named)
        and opened.st_nlink == 1
        and named.st_nlink == 1
        and _cross_interface_identity(_node_identity(opened))
        == _cross_interface_identity(expected)
        == _cross_interface_identity(_node_identity(named))
    )


def _append_gitignore_rules(path: Path, required: bytes) -> bool:
    """Append missing rules through one retained descriptor without replacement."""

    flags = (
        os.O_RDWR
        | os.O_APPEND
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_CLOEXEC", 0)
        | getattr(os, "O_NONBLOCK", 0)
        | getattr(os, "O_BINARY", 0)
    )
    descriptor = -1
    write_started = False
    try:
        descriptor = os.open(path, flags)
        existing, identity = _read_gitignore_descriptor(descriptor, path)
        suffix = _gitignore_suffix(existing, required)
        if suffix is None:
            os.close(descriptor)
            descriptor = -1
            return False
        if len(existing) + len(suffix) > _MAX_GITIGNORE_BYTES:
            raise ScaffoldError(
                [f"refusing to merge .gitignore larger than {_MAX_GITIGNORE_BYTES} bytes"]
            )
        if not _gitignore_identity_matches(descriptor, path, identity):
            raise ScaffoldError([f".gitignore changed before Autoform could append to it: {path}"])
        expected = existing + suffix
        offset = 0
        write_started = True
        while offset < len(suffix):
            written = os.write(descriptor, suffix[offset:])
            if written <= 0:
                raise OSError("short .gitignore append")
            offset += written
        os.fsync(descriptor)
        final, _identity = _read_gitignore_descriptor(descriptor, path)
        if final != expected:
            raise OSError(".gitignore changed during append")
        os.close(descriptor)
        descriptor = -1
        return True
    except ScaffoldError:
        if write_started:
            raise ScaffoldError(
                [
                    ".gitignore rules may have been partially appended; "
                    f"inspect the file before retrying: {path}"
                ]
            ) from None
        raise
    except (OSError, TypeError, ValueError):
        message = (
            ".gitignore rules may have been partially appended; inspect the file before retrying"
            if write_started
            else "cannot safely inspect or append to existing .gitignore"
        )
        raise ScaffoldError([f"{message}: {path}"]) from None
    finally:
        if descriptor >= 0:
            try:
                os.close(descriptor)
            except OSError:
                pass


def _within(path: Path, root: Path) -> bool:
    """True when *path* resolves to somewhere at or beneath *root*.

    Resolution follows symlinks, so this is what confines the scaffold: it is
    not enough to reject a symlinked project root, because a link one level
    down -- `project/blueprint` pointing elsewhere -- redirects the whole vault
    out of the project, and `--force` would then overwrite files there.
    """
    try:
        path.resolve().relative_to(root)
    except (OSError, ValueError):
        return False
    return True


def _case_collisions(root: Path, relatives: list[str]) -> list[str]:
    """Name existing entries that differ from a planned path only in letter case or Unicode form.

    Git, GitHub Actions, and Linux checkouts see only the exact spelling, but a
    case-insensitive filesystem resolves `blueprint/` to an unrelated
    `Blueprint/` Lean library and takes `MkDocs.yml` for `mkdocs.yml`. The walk
    descends only into real directories with the exact spelling, so it never
    lists through a link; the write loop refuses links.
    """

    listings: dict[Path, dict[str, bool]] = {}
    collisions: set[str] = set()
    for relative in relatives:
        directory = root
        for part in Path(relative).parts:
            if directory not in listings:
                try:
                    with os.scandir(directory) as entries:
                        listings[directory] = {entry.name: entry.is_dir(follow_symlinks=False) for entry in entries}
                except (FileNotFoundError, NotADirectoryError):
                    listings[directory] = {}
                except OSError:
                    raise ScaffoldError(
                        [f"cannot list a directory to check for letter-case collisions: {directory}"]
                    ) from None
            folded = unicodedata.normalize("NFC", part).casefold()
            for name in listings[directory]:
                if name != part and unicodedata.normalize("NFC", name).casefold() == folded:
                    variant = (directory / name).relative_to(root).as_posix()
                    managed = (directory / part).relative_to(root).as_posix()
                    collisions.add(
                        f"{variant} differs only in letter case or Unicode form from {managed}, which autoform "
                        f"init manages; rename it to {managed} if it is meant to be that path, or to a different "
                        "name if it is not"
                    )
            if not listings[directory].get(part):
                break
            directory = directory / part
    return sorted(collisions)


def scaffold_project(
    target: str | Path,
    *,
    title: str,
    repository_url: str = "",
    autoform_source: str = "",
    autoform_ref: str = "",
    force: bool = False,
    verify_workflow: bool = True,
) -> ScaffoldResult:
    """Write the blueprint vault, site config, and CI into *target*.

    Existing files are never overwritten unless *force* is set, except that
    missing Autoform rules are appended through a retained regular root
    ``.gitignore`` descriptor. Skipped paths report everything else the repair
    left in place. Without *verify_workflow*, the verify workflow's path gets a
    stub that keeps its name and triggers but only reports that verification is
    off, replacing a workflow already there. A file at that path with the
    stub's marker line is kept even with *force*.
    """

    requested = Path(target).expanduser()
    issues: list[str] = []
    if not title.strip():
        issues.append("project title must not be empty")
    # Checked before resolve(), which would collapse the link and hide it.
    if requested.is_symlink():
        issues.append(f"refusing to scaffold into a symlink: {requested}")
    root = requested.resolve()
    if root.exists() and not root.is_dir():
        issues.append(f"target exists and is not a directory: {root}")
    # A branch name or an abbreviated sha is the same silent failure this
    # gate exists to prevent, just supplied by hand: CI would reinstall a
    # different Autoform later and break a project that was passing.
    # Git treats a sha case-insensitively and always prints lowercase, so an
    # uppercase one pasted from a web UI is valid input, not a mistake.
    given_ref = autoform_ref.strip().lower()
    if given_ref and not _FULL_SHA.fullmatch(given_ref):
        issues.append(
            f"--autoform-ref must be a full 40-character commit sha, not {given_ref!r}; "
            "branches and abbreviated shas do not stay put"
        )
    given_source = ""
    if autoform_source:
        normalized = _normalize_autoform_source(autoform_source)
        if normalized is None:
            issues.append(
                "--autoform-source must be a safe credential-free HTTPS Git URL ending in .git"
            )
        else:
            given_source = normalized
    if issues:
        raise ScaffoldError(issues)

    # Retain the exact bytes that pin discovery validates. A later read
    # could race with a template replacement and generate content different
    # from the commit named by the workflows.
    templates = _read_templates(_TEMPLATES)
    # A ref identifies a commit in one repository. Naming a different source
    # while inheriting this checkout's HEAD produces `git+other.git@our-sha`,
    # which does not resolve there, so an explicit source carries its own ref
    # or none at all.
    source, pinned_ref = (given_source, "") if given_source else _checkout_pin(templates)
    ref = given_ref or pinned_ref
    # CI installs Autoform from a Git ref. Where Autoform lives is a fixed fact
    # worth defaulting; which commit is not, and a guessed one publishes a
    # project whose first CI step fails for a reason no file in it explains. So
    # the ref alone decides: without one the workflows are skipped and reported.
    unpinned = not ref
    planned, omitted = _scaffold_plan(
        templates,
        title=title.strip(),
        repository_url=repository_url.strip(),
        autoform_source=source,
        autoform_ref=ref,
    )
    if not verify_workflow:
        stub_file = _ScaffoldFile(_VERIFY_WORKFLOW, _VERIFY_WORKFLOW_STUB, 0o644)
        # The stub runs no Autoform, so it needs no pinned ref either.
        if _VERIFY_WORKFLOW in omitted:
            planned, omitted = (*planned, stub_file), tuple(path for path in omitted if path != _VERIFY_WORKFLOW)
        else:
            planned = tuple(stub_file if file.relative == _VERIFY_WORKFLOW else file for file in planned)
    turned_off = _verify_workflow_is_off(root / _VERIFY_WORKFLOW)
    # Checked before anything is written, even with --force, so a refusal
    # leaves the project unchanged.
    collisions = _case_collisions(root, [planned_file.relative for planned_file in planned])
    if collisions:
        raise ScaffoldError(collisions)

    written: list[str] = []
    skipped = list(omitted)
    for planned_file in planned:
        destination = root / planned_file.relative
        # Confine every write, not just the root. Reject links outright before
        # checking whether the destination should be skipped: `exists()` is
        # false for a dangling symlink, but opening that path still follows the
        # link and can create a file outside the project.
        probe = root
        for part in Path(planned_file.relative).parts:
            probe = probe / part
            if probe.is_symlink() or (probe.exists() and not _within(probe, root)):
                raise ScaffoldError(
                    [f"refusing to write outside the project through a link: {probe}"]
                )
        if planned_file.relative == _VERIFY_WORKFLOW and turned_off:
            skipped.append(planned_file.relative)
            continue
        replace = force or (planned_file.relative == _VERIFY_WORKFLOW and not verify_workflow)
        if destination.exists() and not replace:
            if planned_file.relative == ".gitignore":
                if _append_gitignore_rules(destination, planned_file.content):
                    written.append(planned_file.relative)
                    continue
            skipped.append(planned_file.relative)
            continue
        destination.parent.mkdir(parents=True, exist_ok=True)
        # Replaced, not truncated, so --force leaves other hard links to the old file alone.
        atomic_write(destination, planned_file.content, mode=planned_file.mode)
        written.append(planned_file.relative)
    # Report omitted workflows and files left alone in template order, as
    # they were before the plan was shared with `project new`.
    order = {_destination(relative): index for index, (relative, _content, _mode) in enumerate(templates)}
    skipped.sort(key=order.__getitem__)

    off = _VERIFY_WORKFLOW if turned_off or not verify_workflow else None
    return ScaffoldResult(title.strip(), tuple(written), tuple(skipped), unpinned, off)


def _verify_workflow_is_off(path: Path) -> bool:
    """Whether *path* holds the stub `init --no-verify-workflow` writes: a line of it starts with the marker."""

    try:
        content, _mode = _read_bounded_regular_file(path, limit=_MAX_TEMPLATE_FILE_BYTES, label="verify workflow")
    except ScaffoldError:
        return False
    return any(_VERIFY_WORKFLOW_OFF_LINE.match(line) for line in content.splitlines())


__all__ = [
    "DEFAULT_AUTOFORM_SOURCE",
    "ScaffoldError",
    "ScaffoldResult",
    "autoform_revision",
    "plugin_pin",
    "scaffold_project",
]

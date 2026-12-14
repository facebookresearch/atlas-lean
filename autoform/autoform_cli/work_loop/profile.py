"""What the work loop knows about one project: its profile.

A profile names the task source, the checks the harness runs before it pushes,
the pull-request conventions and the review bot to follow. It is read from
``--profile FILE``, else from ``.agents/worker/work.toml`` as the base branch's
tip has it (never the checkout's working tree), and otherwise the generic defaults
apply. ``reference/work-loop.md`` documents every key.
"""

from __future__ import annotations

import tempfile
from dataclasses import dataclass
from pathlib import Path

import tomli

from .gitops import GitError, export_tree

PROFILE_SCHEMA = "autoform-work-profile/v1"
PROJECT_PROFILE = Path(".agents") / "worker" / "work.toml"
_PHASES = ("statement", "proof")
_SECTIONS: dict[str, frozenset[str]] = {
    "tasks": frozenset({"command", "tasks_option", "source", "taken_module", "phases", "claims_repo", "claim_issues"}),
    "verify": frozenset({"commands", "publish_check", "publish_check_public", "statement_fidelity", "forbidden"}),
    "pull_request": frozenset({"branch_prefix", "claim_branch_prefix", "body_lines", "blueprint", "claim"}),
    "review": frozenset({"bot", "markers", "checks", "guide", "claim", "skip_paths", "skip_trailers", "max_lines"}),
    "merge": frozenset({"check", "handoff"}),
    "agent": frozenset({"instructions"}),
}
DEFAULT_REVIEW_CLAIM = "I am reviewing this pull request."


class ProfileError(ValueError):
    pass


@dataclass(frozen=True, slots=True)
class Profile:
    """One project's conventions. ``source`` says where the profile came from."""

    source: str = "generic defaults"
    task_command: tuple[str, ...] | None = None
    tasks_option: str | None = None
    #: The task list the command reads, read once per run and passed to it through ``tasks_option``.
    task_source: str | None = None
    taken_module: str | None = None
    phases: tuple[str, ...] = _PHASES
    claims_repo: str | None = None
    #: Open issues whose title starts with this text claim the tasks they name.
    claim_issues: str | None = None
    verify_commands: tuple[tuple[str, ...], ...] = ()
    publish_check: tuple[str, ...] | None = None
    publish_check_public: str | None = None
    statement_fidelity: bool = True
    forbidden: tuple[str, ...] = ()
    branch_prefix: str = "autoform-work/"
    #: Claim branches: a task whose row names its claim branch (``claim_branch``) under this prefix is claimed from
    #: that branch, exactly, as a project's picker finds a claim by its branch's name.
    claim_branch_prefix: str | None = None
    body_lines: tuple[str, ...] = ()
    blueprint: str = "blueprint"
    review_bot: str | None = None
    review_markers: tuple[str, ...] = ()
    review_checks: tuple[str, ...] = ()
    instructions: str = ""
    #: ``"draft"``: an author attempt claims its task with a draft pull request first.
    pr_claim: str | None = None
    #: The review job, on when ``review_guide`` names the project's review guide (and the files it relies on).
    review_guide: tuple[str, ...] = ()
    review_claim: str = DEFAULT_REVIEW_CLAIM
    review_skip_paths: tuple[str, ...] = ()
    #: Commit trailer keys that mark a pull request the review job leaves to people.
    review_skip_trailers: tuple[str, ...] = ()
    review_max_lines: int | None = None
    #: The queue job, on with ``merge_check``: a read-only command printing a JSON verdict on a fork's merge-ready
    #: head; ``merge_handoff`` names the verdict's checks that only a maintainer can clear for a fork.
    merge_check: tuple[str, ...] | None = None
    merge_handoff: tuple[str, ...] = ()


def _strings(value: object, where: str) -> tuple[str, ...]:
    if not isinstance(value, list) or not all(isinstance(item, str) for item in value):
        raise ProfileError(f"{where} must be a list of strings")
    return tuple(value)


def _command(value: object, where: str) -> tuple[str, ...]:
    command = _strings(value, where)
    if not command or not command[0].strip():
        raise ProfileError(f"{where} must name a program")
    return command


def parse_profile(text: str, *, source: str, base_dir: Path | None = None) -> Profile:
    """Parse a profile's TOML; ``base_dir`` resolves ``[agent] instructions``, a file path relative to it."""

    try:
        data = tomli.loads(text)
    except tomli.TOMLDecodeError as error:
        raise ProfileError(f"{source}: not valid TOML: {error}") from None
    if data.get("schema") != PROFILE_SCHEMA:
        raise ProfileError(f"{source}: set schema = {PROFILE_SCHEMA!r}")
    unknown = sorted(set(data) - set(_SECTIONS) - {"schema"})
    if unknown:
        raise ProfileError(f"{source}: unknown table or key {', '.join(unknown)}")
    for section, keys in _SECTIONS.items():
        table = data.get(section, {})
        if not isinstance(table, dict):
            raise ProfileError(f"{source}: [{section}] must be a table")
        extra = sorted(set(table) - keys)
        if extra:
            raise ProfileError(f"{source}: unknown key in [{section}]: {', '.join(extra)}")
    tasks, verify, merge = data.get("tasks", {}), data.get("verify", {}), data.get("merge", {})
    pull_request, review, agent = data.get("pull_request", {}), data.get("review", {}), data.get("agent", {})

    def optional_string(table: dict, key: str, where: str) -> str | None:
        value = table.get(key)
        if value is None:
            return None
        if not isinstance(value, str) or not value.strip():
            raise ProfileError(f"{source}: {where} must be a non-empty string")
        return value

    phases = _strings(tasks.get("phases", list(_PHASES)), f"{source}: [tasks] phases")
    if not phases or any(phase not in _PHASES for phase in phases):
        raise ProfileError(f"{source}: [tasks] phases must list 'statement' and/or 'proof'")
    fidelity = verify.get("statement_fidelity", True)
    if not isinstance(fidelity, bool):
        raise ProfileError(f"{source}: [verify] statement_fidelity must be true or false")
    commands = verify.get("commands", [])
    if not isinstance(commands, list):
        raise ProfileError(f"{source}: [verify] commands must be a list of commands")
    prefix = pull_request.get("branch_prefix", "autoform-work/")
    if not isinstance(prefix, str) or not prefix.endswith("/") or prefix.startswith("/") or ".." in prefix:
        raise ProfileError(f"{source}: [pull_request] branch_prefix must be a relative ref prefix ending in '/'")
    claim_prefix = pull_request.get("claim_branch_prefix")
    if claim_prefix is not None and (not isinstance(claim_prefix, str) or not claim_prefix.endswith("/")
                                     or claim_prefix.startswith("/") or ".." in claim_prefix):
        raise ProfileError(f"{source}: [pull_request] claim_branch_prefix must be a relative ref prefix ending in '/'")
    claim = optional_string(pull_request, "claim", "[pull_request] claim")
    if claim not in (None, "draft"):
        raise ProfileError(f"{source}: [pull_request] claim must be \"draft\"")
    guide = review.get("guide", [])
    guides = (guide,) if isinstance(guide, str) else _strings(guide, f"{source}: [review] guide")
    if any(not name.strip() or name.startswith("/") or ".." in Path(name).parts for name in guides):
        raise ProfileError(f"{source}: [review] guide must name files relative to the repository root")
    if merge and "check" not in merge:
        raise ProfileError(f"{source}: [merge] needs check, the read-only command whose verdict decides")
    max_lines = review.get("max_lines")
    if max_lines is not None and (not isinstance(max_lines, int) or isinstance(max_lines, bool) or max_lines < 1):
        raise ProfileError(f"{source}: [review] max_lines must be a positive whole number")
    instructions = ""
    if (name := optional_string(agent, "instructions", "[agent] instructions")) is not None:
        if base_dir is None:
            raise ProfileError(f"{source}: [agent] instructions needs the profile's directory")
        path = (base_dir / name).resolve()
        if not path.is_relative_to(base_dir.resolve()):
            raise ProfileError(f"{source}: [agent] instructions must stay in the profile's directory")
        try:
            instructions = path.read_text(encoding="utf-8")
        except OSError as error:
            raise ProfileError(f"{source}: cannot read [agent] instructions {name}: {error}") from None
    task_command = tasks.get("command")
    publish_check = verify.get("publish_check")
    return Profile(
        source=source,
        task_command=None if task_command is None else _command(task_command, f"{source}: [tasks] command"),
        tasks_option=optional_string(tasks, "tasks_option", "[tasks] tasks_option"),
        task_source=optional_string(tasks, "source", "[tasks] source"),
        taken_module=optional_string(tasks, "taken_module", "[tasks] taken_module"),
        phases=phases,
        claims_repo=optional_string(tasks, "claims_repo", "[tasks] claims_repo"),
        verify_commands=tuple(
            _command(command, f"{source}: [verify] commands[{index}]") for index, command in enumerate(commands)
        ),
        publish_check=None if publish_check is None else _command(publish_check, f"{source}: [verify] publish_check"),
        publish_check_public=optional_string(verify, "publish_check_public", "[verify] publish_check_public"),
        statement_fidelity=fidelity,
        forbidden=_strings(verify.get("forbidden", []), f"{source}: [verify] forbidden"),
        branch_prefix=prefix,
        claim_branch_prefix=claim_prefix,
        body_lines=_strings(pull_request.get("body_lines", []), f"{source}: [pull_request] body_lines"),
        blueprint=optional_string(pull_request, "blueprint", "[pull_request] blueprint") or "blueprint",
        review_bot=optional_string(review, "bot", "[review] bot"),
        review_markers=_strings(review.get("markers", []), f"{source}: [review] markers"),
        review_checks=_strings(review.get("checks", []), f"{source}: [review] checks"),
        instructions=instructions,
        pr_claim=claim,
        claim_issues=optional_string(tasks, "claim_issues", "[tasks] claim_issues"),
        review_guide=guides,
        review_claim=optional_string(review, "claim", "[review] claim") or DEFAULT_REVIEW_CLAIM,
        review_skip_paths=_strings(review.get("skip_paths", []), f"{source}: [review] skip_paths"),
        review_skip_trailers=_strings(review.get("skip_trailers", []), f"{source}: [review] skip_trailers"),
        review_max_lines=max_lines,
        merge_check=None if "check" not in merge else _command(merge["check"], f"{source}: [merge] check"),
        merge_handoff=_strings(merge.get("handoff", []), f"{source}: [merge] handoff"),
    )


def load_profile(checkout: Path, explicit: Path | None = None, base: str | None = None) -> Profile:
    """The first profile found: ``explicit`` (the operator's), the project's as the base commit ``base`` has it
    (never the checkout's working tree, which a pull request or an agent may have changed), else the defaults."""

    if explicit is not None:
        try:
            text = explicit.read_text(encoding="utf-8")
        except OSError as error:
            raise ProfileError(f"cannot read profile {explicit}: {error}") from None
        return parse_profile(text, source=str(explicit), base_dir=explicit.parent)
    if base is not None:
        with tempfile.TemporaryDirectory(prefix="autoform-work-profile-") as scratch:
            try:
                root = export_tree(checkout, base, PROJECT_PROFILE.parent.as_posix(), Path(scratch) / "tree")
            except GitError as error:
                raise ProfileError(f"cannot read {PROJECT_PROFILE} at {base}: {error}") from None
            path = root / PROJECT_PROFILE
            if path.is_file():
                return parse_profile(path.read_text(encoding="utf-8"), source=f"{PROJECT_PROFILE} at {base[:12]}",
                                     base_dir=path.parent)
    return Profile()

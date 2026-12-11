"""Command line of the work loop: ``autoform work run``, ``status``, ``dashboard`` (bare ``autoform work``) and
``doctor``."""

from __future__ import annotations

import argparse
import json
import os
import signal
import sys
import time
import uuid
from collections.abc import Sequence
from pathlib import Path

from .. import lean_probe
from . import gitops, sandbox
from .agents import AgentSpec, parse_agent_spec, parse_price
from .github import GitHub, GitHubError
from .gitops import GitError
from .profile import Profile, ProfileError, load_profile
from .state import State, default_state_dir
from .tasks import TaskError
from .worker import JOBS, SOLVE_ISSUE, Settings, Worker, WorkerError

#: The engine's own root, the folder holding ``autoform_cli``: the agent's sandbox keeps it readable.
PLUGIN_ROOT = Path(__file__).resolve().parents[2]


def missing_procedure(checkout: Path) -> str:
    """Why the loop cannot start in ``checkout``, if it lacks the procedure the author agent follows, else ``""``."""

    if (checkout / SOLVE_ISSUE).is_file():
        return ""
    return (f"{checkout / SOLVE_ISSUE} is missing: the author agent follows the repository's own procedure for one "
            f"issue, {SOLVE_ISSUE.as_posix()}, so run the loop in a checkout of a repository that has it")


def _positive_int(text: str) -> int:
    if not text.isdigit() or int(text) < 1:
        raise argparse.ArgumentTypeError("expected a positive whole number")
    return int(text)


def _positive_float(text: str) -> float:
    try:
        value = float(text)
    except ValueError:
        raise argparse.ArgumentTypeError("expected a positive number") from None
    if not value > 0 or value == float("inf"):
        raise argparse.ArgumentTypeError("expected a positive number")
    return value


def _agent(text: str) -> AgentSpec:
    try:
        return parse_agent_spec(text)
    except ValueError as error:
        raise argparse.ArgumentTypeError(str(error)) from None


def _price(text: str):
    try:
        return parse_price(text)
    except ValueError as error:
        raise argparse.ArgumentTypeError(str(error)) from None


def _kinds(text: str) -> tuple[str, ...]:
    kinds = tuple(part.strip() for part in text.split(",") if part.strip())
    unknown = [kind for kind in kinds if kind not in JOBS]
    if unknown or not kinds:
        raise argparse.ArgumentTypeError(f"expected job kinds from {', '.join(JOBS)}, separated by commas")
    return kinds


def jobs_of(args: argparse.Namespace) -> frozenset[str]:
    """The kinds of job ``--only`` and ``--skip`` leave a worker."""

    only = {kind for group in (getattr(args, "only", None) or []) for kind in group}
    skip = {kind for group in (getattr(args, "skip", None) or []) for kind in group}
    jobs = frozenset((only or set(JOBS)) - skip)
    if not jobs:
        raise WorkerError("--only and --skip leave no kind of job")
    return jobs


def add_run_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--loop", action="store_true", help="keep doing rounds until stopped (default: one round)")
    parser.add_argument("--only", type=_kinds, action="append", metavar="KIND[,KIND]",
                        help=f"do only these kinds of job: {', '.join(JOBS)} (repeatable)")
    parser.add_argument("--skip", type=_kinds, action="append", metavar="KIND[,KIND]",
                        help="leave these kinds of job out (repeatable)")
    parser.add_argument("--workers", type=_positive_int, default=1, metavar="N", help="run N workers in parallel")
    parser.add_argument(
        "--agent", type=_agent, action="append", default=[], metavar="SPEC",
        help="claude[:MODEL[:EFFORT]] or codex[:MODEL[:EFFORT]]; repeat to give workers different agents "
        "(default: claude if it is installed, else codex)",
    )
    parser.add_argument("--checkout", type=Path, metavar="DIR", help="the project clone (default: this directory)")
    parser.add_argument("--repo", metavar="OWNER/NAME", help="the repository pull requests target (default: origin's)")
    parser.add_argument("--fork", metavar="OWNER/NAME", help="where branches are pushed (default: your fork)")
    parser.add_argument("--claims-repo", metavar="URL", help="the claim board (default: the profile's, else your fork)")
    parser.add_argument("--agent-env", metavar="NAME", action="append", default=[],
                        help="keep this variable in the agent's environment, which holds only what it needs "
                             "and its own backend's (repeatable; for a model deployment's own credentials)")
    parser.add_argument("--unconfined-checks", action="store_true",
                        help="run the build and the profile's commands with no sandbox, where this machine "
                             "offers none; they then run the change's code with everything your account reaches")
    parser.add_argument("--unconfined-agent", action="store_true",
                        help="run the coding agent with no sandbox; it then reads everything your account "
                             "reaches, on a prompt that carries other people's text")
    parser.add_argument("--agent-path", metavar="PATH", action="append", default=[],
                        help="let the agent reach this path inside its sandbox, writable (repeatable; for a "
                             "cache or anything its own install needs)")
    parser.add_argument("--allow-unrecorded-heads", action="store_true",
                        help="repair a pull request whose head this state directory has no record of "
                             "pushing, instead of parking it (another machine's, or a state directory lost)")
    parser.add_argument("--profile", type=Path, metavar="FILE", help="a work-loop profile (autoform-work-profile/v1)")
    parser.add_argument("--tasks", dest="tasks_override", metavar="FILE_OR_URL", help="read the task list from here")
    parser.add_argument("--task", dest="only_task", metavar="ID", help="work only this article id or node id")
    parser.add_argument("--phase", action="append", choices=("statement", "proof"), default=[],
                        help="phases to take (default: the profile's)")
    parser.add_argument("--branch-prefix", metavar="PREFIX", help="prefix of pushed branches (default: the profile's)")
    parser.add_argument("--state-dir", type=Path, metavar="DIR",
                        help="the shared state directory (default: $XDG_STATE_HOME/autoform/work/OWNER__NAME)")
    parser.add_argument("--budget", type=_positive_float, metavar="USD", help="stop once the agents cost this much")
    parser.add_argument("--attempt-budget", type=_positive_float, metavar="USD",
                        help="cap one Claude Code run's cost (Claude's --max-budget-usd)")
    parser.add_argument("--price", type=_price, metavar="input=N,cached=N,output=N",
                        help="dollars per million tokens, to cost Codex runs (needed with --budget)")
    parser.add_argument("--max-attempts", type=_positive_int, metavar="N",
                        help="author at most N tasks; with --loop, keep following their pull requests, then exit")
    parser.add_argument("--max-open-prs", type=_positive_int, default=5, metavar="N",
                        help="author nothing new while N loop pull requests are open (default: 5)")
    parser.add_argument("--max-hours", type=_positive_float, metavar="H", help="stop after H hours")
    parser.add_argument("--max-repairs", type=_positive_int, default=3, metavar="N",
                        help="repair rounds per pull request before it is left to a person (default: 3)")
    parser.add_argument("--attempt-minutes", type=_positive_float, default=120.0, metavar="M",
                        help="time limit of one author attempt's agent (default: 120)")
    parser.add_argument("--claude-arg", action="append", default=[], metavar="ARG",
                        help="extra argument for every Claude Code run (repeatable; write --claude-arg=--flag)")
    parser.add_argument("--codex-arg", action="append", default=[], metavar="ARG",
                        help="extra argument for every Codex run (repeatable; write --codex-arg=--flag)")
    parser.add_argument("--triage", type=_agent, metavar="SPEC",
                        help="have this agent rate each task's feasibility (1-5) first, and author only those rated "
                        "at least --min-score")
    parser.add_argument("--min-score", type=int, choices=range(1, 6), default=4, metavar="N",
                        help="the lowest triage score to author (default: 4)")
    parser.add_argument("--label", action="append", default=[], metavar="NAME",
                        help="label each new pull request with this existing label, when your account may")
    parser.add_argument("--no-co-author", action="store_true",
                        help="leave the agent's Co-authored-by trailer out of commits")
    parser.add_argument("--dry-run", action="store_true",
                        help="stop each attempt before its first push, keeping the commit in the worktree")
    parser.add_argument("--run-id", help=argparse.SUPPRESS)


def add_status_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--checkout", type=Path, metavar="DIR", help="the project clone (default: this directory)")
    parser.add_argument("--repo", metavar="OWNER/NAME", help="the repository (default: origin's)")
    parser.add_argument("--state-dir", type=Path, metavar="DIR", help="the shared state directory")
    parser.add_argument("--json", action="store_true", help="write stable machine-readable output")


def add_dashboard_arguments(parser: argparse.ArgumentParser) -> None:
    add_status_arguments(parser)
    parser.add_argument("--fork", metavar="OWNER/NAME", help="where branches are pushed (default: your fork)")
    parser.add_argument("--profile", type=Path, metavar="FILE", help="a work-loop profile (autoform-work-profile/v1)")


def add_doctor_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--checkout", type=Path, metavar="DIR", help="the project clone (default: this directory)")
    parser.add_argument("--repo", metavar="OWNER/NAME", help="the repository (default: origin's)")
    parser.add_argument("--profile", type=Path, metavar="FILE", help="a work-loop profile (autoform-work-profile/v1)")
    parser.add_argument("--json", action="store_true", help="write stable machine-readable output")


def _origin_repository(checkout: Path) -> str | None:
    url = gitops.git(checkout, "remote", "get-url", "origin", check=False).stdout.strip()
    return gitops.github_repository(url) if url else None


def _resolve_repository(github: GitHub, checkout: Path, explicit: str | None) -> dict[str, object]:
    name = explicit or _origin_repository(checkout)
    if not name:
        raise WorkerError("pass --repo OWNER/NAME: this checkout's origin is not a GitHub repository")
    info = github.repository(name)
    if not explicit and info.get("fork") and isinstance(info.get("source"), dict):
        info = github.repository(str(info["source"]["full_name"]))
    return info


def _child_argv(argv: Sequence[str], run_id: str) -> list[str]:
    out: list[str] = []
    skip = False
    for item in argv:
        if skip:
            skip = False
            continue
        if item == "--workers":
            skip = True
            continue
        if item.startswith("--workers="):
            continue
        out.append(item)
    return out + ["--run-id", run_id]


def supervise(argv: Sequence[str], workers: int, run_id: str, state: State) -> int:
    """Run ``workers`` worker processes; restart one that crashes, stop all on SIGINT or SIGTERM."""

    children: dict[int, lean_probe.Session] = {}
    restarts = dict.fromkeys(range(1, workers + 1), 0)
    stopping = False
    statuses: dict[int, int] = {}

    def spawn(index: int) -> None:
        if stopping:
            return
        # Isolated (-I): a worker imports the engine it was installed as, never a copy in the directory it starts in
        # or on PYTHONPATH.
        command = [sys.executable, "-I", "-m", "autoform_cli", *_child_argv(argv, run_id)]
        children[index] = lean_probe.start_session(command)

    def pause(seconds: float) -> None:
        deadline = time.monotonic() + seconds
        while not stopping and time.monotonic() < deadline:
            time.sleep(min(1.0, deadline - time.monotonic()))

    def stop(signum: int, frame: object) -> None:
        nonlocal stopping
        stopping = True
        for child in children.values():
            if child.process.poll() is None:
                try:
                    os.killpg(child.process.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass

    signal.signal(signal.SIGINT, stop)
    signal.signal(signal.SIGTERM, stop)
    state.event("supervisor-start", workers=workers, pid=os.getpid())
    for index in range(1, workers + 1):
        spawn(index)
        pause(2)
    while children:
        time.sleep(2)
        for index, child in list(children.items()):
            status = child.process.poll()
            if status is None:
                continue
            del children[index]
            statuses[index] = status
            crashed = status not in (0, 130) and status > 0
            if crashed and not stopping and state.stop_file() is None and restarts[index] < 5:
                restarts[index] += 1
                state.event("worker-restart", index=index, status=status, restarts=restarts[index])
                pause(30 * restarts[index])
                spawn(index)
    state.event("supervisor-stop", statuses=statuses)
    return max(statuses.values(), default=0)


def trusted_profile(checkout: Path, repository: str, base_branch: str, explicit: Path | None) -> Profile:
    """The operator's ``--profile``, else the project's profile as the base branch's tip has it (fetched now),
    never the working tree's: its commands run with a GitHub token."""

    if explicit is not None:
        return load_profile(checkout, explicit)
    return load_profile(checkout, base=gitops.fetch_branch(checkout, repository, base_branch))


def run_command(args: argparse.Namespace) -> int:
    try:
        return _run(args)
    except (WorkerError, GitHubError, GitError, ProfileError, TaskError, ValueError, RuntimeError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2


def _run(args: argparse.Namespace) -> int:
    if os.name != "posix":
        raise WorkerError("`autoform work run` needs Linux or macOS")
    # Before anything else, a dry run and a supervisor included: no GitHub call, no fork, no worker.
    confinement = sandbox.mechanism()
    unconfined_checks = bool(getattr(args, "unconfined_checks", False))
    unconfined_agent = bool(getattr(args, "unconfined_agent", False))
    allow_unrecorded_heads = bool(getattr(args, "allow_unrecorded_heads", False))
    refused = sandbox.refusal(found=confinement, unconfined_checks=unconfined_checks,
                              unconfined_agent=unconfined_agent)
    if refused:
        raise WorkerError(refused)
    # Each opt-out is the operator's own and is said out loud: here, in the start line and in the ledger.
    for flag, said, what in (
            ("--unconfined-checks", unconfined_checks, "the checks run the change's own code with no sandbox"),
            ("--unconfined-agent", unconfined_agent, "the agent runs on other people's text with no sandbox"),
            ("--allow-unrecorded-heads", allow_unrecorded_heads,
             "a head this state directory has no record of pushing is built rather than parked")):
        if said:
            print(f"autoform work: {flag}: {what}", file=sys.stderr, flush=True)
    checkout = gitops.toplevel((args.checkout or Path.cwd()).resolve())
    refused = missing_procedure(checkout)
    if refused:
        raise WorkerError(refused)
    github = GitHub()
    login = github.viewer()
    info = _resolve_repository(github, checkout, args.repo)
    repository, base_branch = str(info["full_name"]), str(info.get("default_branch") or "main")
    profile = trusted_profile(checkout, repository, base_branch, args.profile)
    jobs = jobs_of(args)
    for kind, key, value in (("queue", "[merge] check", profile.merge_check),
                             ("review", "[review] guide", profile.review_guide)):
        if not value and any(kind in group for group in (args.only or [])):
            print(f"autoform work: the profile ({profile.source}) has no {key}, so the {kind} job does nothing",
                  file=sys.stderr, flush=True)
    state_dir = args.state_dir or default_state_dir(repository)
    run_id = args.run_id or os.environ.get("AUTOFORM_WORK_RUN") or uuid.uuid4().hex[:12]
    agents = list(args.agent)
    if not agents:
        found = next((name for name in ("claude", "codex") if lean_probe.find_program(name)), None)
        if found is None:
            raise WorkerError("install and log in to Claude Code (`claude`) or Codex (`codex`), or pass --agent")
        agents = [AgentSpec(found)]
    costed = agents + ([args.triage] if args.triage else [])
    if args.budget is not None and args.price is None and any(spec.backend == "codex" for spec in costed):
        raise WorkerError("Codex reports tokens, not dollars: pass --price with --budget to cost its runs")
    if args.workers > 1:
        state = State(state_dir, worker="supervisor", run=run_id)
        print(f"autoform work: {args.workers} workers on {repository}, state in {state_dir}", flush=True)
        return supervise(args.argv, args.workers, run_id, state)
    shared = State(state_dir)
    index = shared.hold_slot()
    worker_id = f"{login}-{shared.site_id()}-w{index}"
    fork = args.fork or github.fork_of(repository)
    if fork is None:
        # Only authoring pushes branches: no other job, and no dry run, creates a fork.
        if args.dry_run or "author" not in jobs:
            fork = f"{login}/{repository.split('/', 1)[1]}"
        else:
            fork = github.create_fork(repository)
            print(f"autoform work: forked {repository} as {fork}", flush=True)
    profile_prefix = args.branch_prefix or profile.branch_prefix
    if not profile_prefix.endswith("/"):
        raise WorkerError("--branch-prefix must end with '/'")
    state = State(state_dir, worker=worker_id, run=run_id)
    if args.budget is None and args.loop:
        print("autoform work: no --budget: the agents run until you stop the loop", file=sys.stderr, flush=True)
    agent = agents[(index - 1) % len(agents)]
    if "review" in jobs and profile.review_guide and agent.backend != "claude":
        jobs = jobs - {"review"}
        print(f"autoform work: {worker_id} leaves the review job out: a review runs with web tools only, which "
              "Claude Code can be held to and Codex cannot", file=sys.stderr, flush=True)
    tasks_override = args.tasks_override
    if tasks_override and "://" not in tasks_override and Path(tasks_override).exists():
        # The picker runs from the base checkout, so a local task file is named by its absolute path.
        tasks_override = str(Path(tasks_override).resolve())
    settings = Settings(
        repository=repository,
        checkout=checkout,
        base_branch=base_branch,
        push_repository=fork,
        claims_repo=args.claims_repo or profile.claims_repo or gitops.remote_url(fork),
        login=login,
        author=gitops.identity(checkout),
        plugin_root=PLUGIN_ROOT,
        agent=agent,
        worker_id=worker_id,
        run_id=run_id,
        branch_prefix=profile_prefix,
        loop=args.loop,
        dry_run=args.dry_run,
        tasks_override=tasks_override,
        only_task=args.only_task,
        phases=tuple(args.phase) or profile.phases,
        budget=args.budget,
        attempt_budget=args.attempt_budget,
        max_attempts=args.max_attempts,
        max_open_prs=args.max_open_prs,
        max_hours=args.max_hours,
        max_repairs=args.max_repairs,
        attempt_timeout=args.attempt_minutes * 60,
        agent_args={"claude": tuple(args.claude_arg), "codex": tuple(args.codex_arg)},
        triage=args.triage,
        min_score=args.min_score,
        price=args.price,
        co_author=not args.no_co_author,
        labels=tuple(args.label),
        jobs=jobs,
        agent_env_extra=tuple(getattr(args, "agent_env", []) or ()),
        agent_paths=tuple(Path(name).resolve() for name in (getattr(args, "agent_path", []) or ())),
        unconfined_checks=unconfined_checks,
        unconfined_agent=unconfined_agent,
        allow_unrecorded_heads=allow_unrecorded_heads,
    )
    agent_env = dict(os.environ)
    # Claim-board pushes run git in this process's environment: take HTTPS credentials from gh, as pushes do.
    os.environ.update(gitops.credential_env(os.environ, github.gh))
    worker = Worker(settings, profile, state, github, env=agent_env)
    # From here this process is the parent of anything a sandboxed run leaves behind, so the worker can
    # stop it before it reads or writes what that run could reach.
    worker.subreaper = sandbox.become_subreaper()
    worker.install_signal_handlers()
    print(
        f"autoform work: {worker_id} on {repository} ({profile.source}), agent {settings.agent.label}, "
        f"jobs {','.join(kind for kind in JOBS if kind in jobs)}, "
        f"pushing to {fork}, claims on {settings.claims_repo}, state in {state_dir}, "
        f"checks confined by {'nothing (--unconfined-checks)' if unconfined_checks else confinement}, "
        f"agent by {'nothing (--unconfined-agent)' if unconfined_agent else confinement}"
        + (", heads it has no record of pushing allowed (--allow-unrecorded-heads)"
           if allow_unrecorded_heads else ""),
        flush=True,
    )
    return worker.run()


def _status_root(args: argparse.Namespace) -> tuple[Path | None, str]:
    """The state directory ``work status`` reads, as ``work run`` resolves it, or why there is none."""

    repository: str | None = getattr(args, "repo", None)
    state_dir: Path | None = getattr(args, "state_dir", None)
    if not repository and not state_dir:
        try:
            checkout = gitops.toplevel((getattr(args, "checkout", None) or Path.cwd()).resolve())
            repository = _origin_repository(checkout)
            # The repository `work run` resolves: a fork clone's state is its source's.
            repository = str(_resolve_repository(GitHub(), checkout, None)["full_name"])
        except (GitError, GitHubError, WorkerError) as error:
            if not repository:
                return None, str(error)
    if not repository and not state_dir:
        return None, "pass --repo or --state-dir"
    return state_dir or default_state_dir(str(repository)), ""


def status_report(root: Path) -> dict[str, object]:
    state = State(root)
    records = sorted(
        (record for record in (state.read_json(path, {}) for path in (root / "prs").glob("*.json"))
         if isinstance(record, dict) and isinstance(record.get("number"), int)),
        key=lambda record: record["number"],
    )
    events = state.lines(state.ledger_path)
    outcomes: dict[str, int] = {}
    for row in events:
        if row.get("event") == "round" and row.get("phase") == "author":
            key = str(row.get("outcome"))
            outcomes[key] = outcomes.get(key, 0) + 1
    return {
        "schema": "autoform-work-status/v1",
        "state_dir": str(root),
        "spent_usd": state.spent(),
        "attempts": state.attempts(),
        "author_outcomes": outcomes,
        "stop_file": str(root / "STOP") if (root / "STOP").exists() else None,
        "pull_requests": [
            {key: record.get(key) for key in ("number", "url", "task", "branch", "agent", "repairs", "merges",
                                              "ready_head", "parked", "closed", "opened_at")}
            for record in records
        ],
    }


def print_status(report: dict[str, object]) -> None:
    outcomes = report["author_outcomes"]
    print(f"State: {report['state_dir']}")
    print(f"Spent: ${report['spent_usd']:.2f} over {report['attempts']} author attempts")
    if outcomes:
        print("Author outcomes: " + ", ".join(f"{key} {value}" for key, value in sorted(outcomes.items())))  # type: ignore[union-attr]
    if report["stop_file"]:
        print(f"STOP file present: {report['stop_file']}")
    for record in report["pull_requests"]:  # type: ignore[union-attr]
        if record.get("closed"):
            status = str(record["closed"])
        elif record.get("parked"):
            status = f"parked ({record['parked']})"
        elif record.get("ready_head"):
            status = "merge-ready at " + str(record["ready_head"])[:12]
        else:
            status = "open"
        print(f"#{record['number']} {status} - {record.get('task')} {record.get('url') or ''}".rstrip())


def status_command(args: argparse.Namespace) -> int:
    root, problem = _status_root(args)
    if root is None:
        print(f"error: {problem}", file=sys.stderr)
        return 2
    if not root.is_dir():
        print(f"error: no work-loop state in {root}", file=sys.stderr)
        return 2
    report = status_report(root)
    if args.json:
        print(json.dumps(report, sort_keys=True, separators=(",", ":")))
        return 0
    print_status(report)
    return 0


def dashboard_command(args: argparse.Namespace) -> int:
    """What each job would do now, reading only, then what ``work status`` prints (bare ``autoform work``)."""

    try:
        return _dashboard(args)
    except (WorkerError, GitHubError, GitError, ProfileError, TaskError, ValueError, RuntimeError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2


def _dashboard(args: argparse.Namespace) -> int:
    if os.name != "posix":
        raise WorkerError("`autoform work` needs Linux or macOS")
    checkout = gitops.toplevel((getattr(args, "checkout", None) or Path.cwd()).resolve())
    github = GitHub()
    login = github.viewer()
    info = _resolve_repository(github, checkout, getattr(args, "repo", None))
    repository, base_branch = str(info["full_name"]), str(info.get("default_branch") or "main")
    profile = trusted_profile(checkout, repository, base_branch, getattr(args, "profile", None))
    root = getattr(args, "state_dir", None) or default_state_dir(repository)
    fork = getattr(args, "fork", None) or github.fork_of(repository) or f"{login}/{repository.split('/', 1)[1]}"
    try:
        author = gitops.identity(checkout)
    except GitError:
        author = ("", "")
    # It writes nothing to GitHub; locally it keeps the base checkout the task picker runs from in the state.
    state = State(root, worker="dashboard")
    agent = AgentSpec("claude" if lean_probe.find_program("claude") or not lean_probe.find_program("codex") else "codex")
    settings = Settings(
        repository=repository, checkout=checkout, base_branch=base_branch, push_repository=fork,
        claims_repo=profile.claims_repo or gitops.remote_url(fork), login=login, author=author,
        plugin_root=PLUGIN_ROOT, agent=agent, worker_id=f"{login}-{state.site_id()}-w0",
        run_id="dashboard", branch_prefix=profile.branch_prefix, dry_run=True, phases=profile.phases,
    )
    plan = Worker(settings, profile, state, github).plan()
    report = status_report(root)
    data = {"schema": "autoform-work-dashboard/v1", "repository": repository, "login": login,
            "profile": profile.source, **plan, "status": report}
    if getattr(args, "json", False):
        print(json.dumps(data, sort_keys=True, separators=(",", ":"), default=str))
        return 0
    print(f"autoform work on {repository} as {login} ({profile.source})")
    if plan["pull_requests"]:
        print("Your loop's pull requests:")
        for pr in plan["pull_requests"]:  # type: ignore[union-attr]
            print(f"  #{pr['number']} {pr['action']}: {pr['reason']} {pr['url']}".rstrip())
    print("What a round would do, in the order it tries the jobs:")
    for kind in JOBS:
        job = plan["jobs"][kind]  # type: ignore[index]
        print(f"  {kind:<7} {job['summary']}")
    print("")
    print_status(report)
    return 0


def doctor_command(args: argparse.Namespace) -> int:
    """Check what a worker needs, each with the exact fix; exit 1 only when a worker could not run."""

    checks: list[dict[str, str]] = []

    def add(name: str, status: str, detail: str, fix: str = "") -> None:
        checks.append({"name": name, "status": status, "detail": detail, "fix": fix})

    checkout: Path | None = None
    try:
        checkout = gitops.toplevel((args.checkout or Path.cwd()).resolve())
        add("checkout", "ok", str(checkout))
    except GitError as error:
        add("checkout", "fail", str(error).splitlines()[0][:300], "run it in your clone of the project, or pass --checkout")
    add("autoform", "ok", f"engine at {PLUGIN_ROOT}")
    if checkout is not None:
        if missing_procedure(checkout):
            add("procedure", "fail", f"{checkout / SOLVE_ISSUE} is missing",
                f"run it in a checkout of a repository whose author procedure is {SOLVE_ISSUE.as_posix()}")
        else:
            add("procedure", "ok", SOLVE_ISSUE.as_posix())
    github: GitHub | None = None
    login = ""
    try:
        github = GitHub()
        login = github.viewer()
    except GitHubError as error:
        add("gh login", "fail", str(error)[:300], "install the GitHub CLI and run `gh auth login`")
    if github is not None and login:
        try:
            headers = github.call("api", "user", "--include").split("\r\n\r\n", 1)[0].split("\n\n", 1)[0]
        except GitHubError:
            headers = ""
        scopes = next((line.split(":", 1)[1].strip() for line in headers.splitlines()
                       if line.lower().startswith("x-oauth-scopes:")), None)
        if scopes is None:
            add("gh login", "ok", f"{login} (the token lists no scopes: a fine-grained or app token)")
        elif not {"repo", "public_repo"} & {scope.strip() for scope in scopes.split(",")}:
            add("gh login", "fail", f"{login}, scopes: {scopes or 'none'}; pushing a branch needs repo or public_repo",
                "gh auth refresh -h github.com -s repo")
        else:
            add("gh login", "ok", f"{login}, scopes: {scopes}")
    repository, base_branch = "", "main"
    profile: Profile | None = None
    if checkout is not None and github is not None and login:
        try:
            info = _resolve_repository(github, checkout, args.repo)
            repository, base_branch = str(info["full_name"]), str(info.get("default_branch") or "main")
            add("repository", "ok", repository)
        except (GitHubError, WorkerError) as error:
            add("repository", "fail", str(error)[:300], "pass --repo OWNER/NAME, or give the clone a GitHub origin")
    if checkout is not None:
        try:
            name, email = gitops.identity(checkout)
            add("git identity", "ok", f"{name} <{email}>")
        except GitError:
            add("git identity", "fail", "user.name or user.email is not set; the loop commits as you",
                f'git -C {checkout} config user.name "Your Name" && git -C {checkout} config user.email you@example.com')
    agents = [name for name in ("claude", "codex") if lean_probe.find_program(name)]
    if agents:
        add("agents", "ok", ", ".join(agents) + " on PATH (not checked: that each is logged in)")
    else:
        add("agents", "fail", "neither claude nor codex is on PATH",
            "install Claude Code (`claude`) or Codex (`codex`) and log in to it")
    if checkout is not None:
        toolchain = checkout / "lean-toolchain"
        lake = lean_probe.find_program("lake")
        if not toolchain.is_file():
            add("lean", "warn", "no lean-toolchain in the checkout", "")
        elif not lake:
            add("lean", "warn", f"lake is not on PATH ({toolchain.read_text(encoding='utf-8').strip()})",
                "install elan (https://github.com/leanprover/elan), which provides lake")
        else:
            add("lean", "ok", f"lake at {lake}, toolchain {toolchain.read_text(encoding='utf-8').strip()}")
        if toolchain.is_file():
            packages, build = checkout / ".lake" / "packages", checkout / ".lake" / "build"
            if not packages.is_dir():
                add(".lake packages", "warn", "none: an author attempt or a repair builds every dependency",
                    f"cd {checkout} && lake exe cache get   # Mathlib projects; else `lake build`")
            elif not build.is_dir():
                add(".lake packages", "warn", "dependencies present, the project is not built",
                    f"cd {checkout} && lake build   # or the project's own way to fetch a build")
            else:
                add(".lake packages", "ok", "dependencies and a build are present")
    if checkout is not None:
        try:
            # The project's profile as its base branch has it; without the repository, only --profile is read.
            profile = (trusted_profile(checkout, repository, base_branch, args.profile) if repository
                       else load_profile(checkout, args.profile))
            jobs = ["fix", *(["queue"] if profile.merge_check else []), *(["review"] if profile.review_guide else []),
                    "author" + (" (draft claim)" if profile.pr_claim == "draft" else "")]
            add("profile", "ok", f"{profile.source}: jobs {', '.join(jobs)}")
            if profile.review_guide and "claude" not in agents:
                add("review", "warn", "the review job runs only with Claude Code, which can be held to web tools; "
                    "Codex cannot, so a Codex worker leaves the job out", "install Claude Code (`claude`) to review")
        except ProfileError as error:
            add("profile", "fail", str(error)[:500], "fix the profile, or pass --profile FILE")
        except GitError as error:
            add("profile", "fail", f"cannot fetch the base branch to read its profile: {str(error)[-300:]}",
                "check the network and the repository, or pass --profile FILE")
    if github is not None and repository:
        try:
            fork = github.fork_of(repository)
        except GitHubError as error:
            add("fork", "warn", f"cannot read your forks: {str(error)[:200]}", "")
        else:
            if fork:
                add("fork", "ok", fork)
            else:
                add("fork", "warn", "none yet: `autoform work run` forks the repository when it starts with the author job",
                    f"gh repo fork {repository} --clone=false, or pass --fork OWNER/NAME")
    failed = any(check["status"] == "fail" for check in checks)
    if args.json:
        print(json.dumps({"schema": "autoform-work-doctor/v1", "ok": not failed, "checks": checks},
                         sort_keys=True, separators=(",", ":")))
    else:
        for check in checks:
            print(f"{check['status'].upper() if check['status'] == 'fail' else check['status']:<5} "
                  f"{check['name']}: {check['detail']}")
            if check["fix"] and check["status"] != "ok":
                print(f"      fix: {check['fix']}")
        print("A worker can run." if not failed else "A worker cannot run until the failures above are fixed.")
    return 1 if failed else 0

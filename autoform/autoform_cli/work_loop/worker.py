"""One worker of the loop: rounds, pull-request maintenance and author attempts."""

from __future__ import annotations

import hashlib
import json
import os
import random
import re
import secrets
import shutil
import signal
import socket
import sys
import sysconfig
import tempfile
import threading
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path

from .. import lean_probe
from ..claims import ClaimBoard, ClaimTransportError, author_claim_key
from . import gitops, prstate, sandbox, verify, workspace
from .agents import AgentRunner, AgentSpec, Price, Stopped, Usage, agent_env, check_env, confined, read_report
from .github import GitHub, GitHubError, SecretError, refuse_secrets
from .gitops import GitError
from .profile import Profile
from .prstate import parse_marker
from .review import (
    CODEOWNERS_PATHS,
    VERDICTS,
    author_comments,
    lasting_problem,
    owners_of,
    parse_codeowners,
    parse_report,
    pick_problem,
    reply_body,
    reserved,
    review_body,
    search_problem,
)
from .state import State, parse_time, utc_now
from .tasks import (
    TaskError,
    TaskList,
    candidates,
    claim_target,
    declarations,
    generic_taken,
    load_tasks,
    run_taken,
    task_id,
    tasks_named_by,
)

PROMPTS = Path(__file__).resolve().parent / "prompts"
_RULE_FILES = ("AGENTS.md", "CLAUDE.md", "CONTRIBUTING.md", "REVIEWING.md")
#: The project's own procedure for one issue, which the author agent follows: a path in the repository the worker
#: works on, never in the engine's install folder. The loop refuses to start in a checkout without it.
SOLVE_ISSUE = Path(".agents") / "skills" / "atlas-solve-issue" / "SKILL.md"
#: The anchor of its section the author agent follows, "A statement or proof task".
SOLVE_ISSUE_TASK = "a-statement-or-proof-task"
_MAX_BODY = 60000
SNAPSHOT_SECONDS = 120.0
# Holds a draft's verified commit, in the checkout, until the fork's branch has it.
PROOF_REF = "refs/autoform-work/proof/"
# Why the loop parks a pull request whose reply the outgoing-text filter refused (it never quotes the text).
WITHHELD = "a reply was withheld by the outgoing-text filter"
TASKS_SECONDS = 600.0
# How many unscored tasks one round may have the triage agent rate before it gives up for the round.
TRIAGE_PER_ROUND = 8
BACKOFF_SECONDS = 900.0
# The kinds of job a round tries, in this order: the first that applies is the round's (--only, --skip).
JOBS = ("fix", "queue", "review", "author")
# How long the queue job waits before running the merge command again on an unchanged head and set of reviews.
QUEUE_RETRY_SECONDS = 3600.0
# Why the loop closes the draft of an attempt that ends without a pull request, by the attempt's outcome: fixed
# sentences, since an agent's notes or local output may hold private detail.
DRAFT_CLOSED = "its attempt stopped before its change passed the loop's checks"
DRAFT_REASONS = {
    "blocked": "the agent found the task blocked (its statement may be false or vacuous, or need theory nobody has "
               "formalized yet)",
    "stale-task": "the base branch no longer has this task as it was",
    "claimed-by-older": "an older pull request or claim issue takes its task, and the first claim stands",
}
# Round outcomes that count towards stopping a worker after --max-failures in a row, and those that reset it.
FAILED_OUTCOMES = frozenset({"error", "failed", "verify-failed", "publish-check-failed", "review-failed"})
PRODUCTIVE_OUTCOMES = frozenset({"pr-opened", "pushed", "answered", "contested", "no-change", "dry-run-ready",
                                 "handed-off", "reviewed", "replied", "dry-run-review"})
# What the project's own commands (task picker, merge check and command, publication check) see of the environment.
_PROJECT_VARIABLES = frozenset({
    "PATH", "HOME", "USER", "LOGNAME", "LANG", "LC_ALL", "LC_CTYPE", "TZ", "TMPDIR", "TERM", "SSL_CERT_FILE",
    "SSL_CERT_DIR", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE", "XDG_CACHE_HOME", "XDG_CONFIG_HOME", "XDG_DATA_HOME",
    "http_proxy", "https_proxy", "no_proxy", "all_proxy", "HTTP_PROXY", "HTTPS_PROXY", "NO_PROXY", "ALL_PROXY",
})
# How long the review job leaves a pull request it found it may not review at a head, and a claimed one with
# nothing due.
INELIGIBLE_SECONDS = 600.0
QUIET_SECONDS = 300.0
# What a review prompt holds at most of the diff, and of the changed files' contents.
_MAX_DIFF = 400_000
_MAX_FILES = 300_000


class WorkerError(RuntimeError):
    pass


@dataclass(frozen=True, slots=True)
class Settings:
    repository: str
    checkout: Path
    base_branch: str
    push_repository: str
    claims_repo: str
    login: str
    author: tuple[str, str]
    plugin_root: Path
    agent: AgentSpec
    worker_id: str
    run_id: str
    branch_prefix: str
    loop: bool = False
    dry_run: bool = False
    tasks_override: str | None = None
    only_task: str | None = None
    phases: tuple[str, ...] = ("statement", "proof")
    budget: float | None = None
    attempt_budget: float | None = None
    max_attempts: int | None = None
    max_open_prs: int = 5
    max_hours: float | None = None
    max_repairs: int = 3
    max_merges: int = 5
    attempt_timeout: float = 7200.0
    fix_timeout: float = 3600.0
    max_failures: int = 5
    idle_seconds: float = 120.0
    agent_args: Mapping[str, tuple[str, ...]] = field(default_factory=dict)
    triage: AgentSpec | None = None
    min_score: int = 4
    price: Price | None = None
    co_author: bool = True
    labels: tuple[str, ...] = ()
    jobs: frozenset[str] = frozenset(JOBS)
    #: Variables the operator asked to keep in the agent's environment (``--agent-env``).
    agent_env_extra: tuple[str, ...] = ()
    #: Paths the operator asked to leave the agent inside its sandbox (``--agent-path``).
    agent_paths: tuple[Path, ...] = ()
    #: The operator chose to run the checks with no sandbox (``--unconfined-checks``).
    unconfined_checks: bool = False
    #: The operator chose to run the agent with no sandbox (``--unconfined-agent``).
    unconfined_agent: bool = False
    #: The operator chose to build a head this state directory has no record of pushing.
    allow_unrecorded_heads: bool = False
    started: float = field(default_factory=time.time)


def render(name: str, values: Mapping[str, str]) -> str:
    """Fill ``{{key}}`` fields of a prompt template; an unknown field is an error."""

    text = (PROMPTS / name).read_text(encoding="utf-8")

    def field_value(match: re.Match[str]) -> str:
        key = match.group(1)
        if key not in values:
            raise KeyError(f"prompt {name} has no value for {key}")
        return values[key]

    return re.sub(r"\{\{(\w+)\}\}", field_value, text)


def marker(fields: Mapping[str, object]) -> str:
    return f"<!-- autoform-work {json.dumps(dict(fields), sort_keys=True, separators=(',', ':'))} -->"


def text_key(title: object, body: object) -> str:
    """A pull request's title and body, compared exactly but for what GitHub's API changes in transit: CRLF line
    endings, and one trailing newline. Indentation and every other space count: they can change the Markdown."""

    def raw(text: object) -> str:
        text = str(text or "").replace("\r\n", "\n")
        return text[:-1] if text.endswith("\n") else text

    return hashlib.sha1(json.dumps([raw(title), raw(body)]).encode()).hexdigest()


def _merge_verdict(text: str | None, head: str) -> dict[str, object] | None:
    """A merge check's complete verdict on ``head``: a JSON object with a boolean ``ready``, the ``head`` it checked
    (which must be ``head``) and its ``checks``, each with a ``name`` and a boolean ``ok``, and no partial
    (``only``) selection; ``None`` for anything else, which is never ready."""

    try:
        data = json.loads(text or "")
    except ValueError:
        return None
    if not isinstance(data, dict):
        return None
    checks = data.get("checks")
    if (not isinstance(data.get("ready"), bool) or data.get("head") != head or not isinstance(checks, list)
            or not checks or data.get("only") is not None
            or not all(isinstance(check, dict) and isinstance(check.get("name"), str) and isinstance(check.get("ok"), bool)
                       for check in checks)
            # Not ready, yet nothing failed; or ready, yet something failed.
            or data["ready"] == any(not check["ok"] for check in checks)):
        return None
    return data


def _verdict_summary(verdict: Mapping[str, object] | None, done) -> str:
    """One line of a merge check: its verdict and failing checks, or the end of its output."""

    if verdict is None:
        return ((done.stdout or "") + (done.stderr or "")).strip()[-2000:]
    failing = [str(check["name"]) for check in verdict["checks"] if not check["ok"]]  # type: ignore[union-attr]
    return ("READY" if verdict["ready"] else "NOT READY") + (f"; failing: {', '.join(failing)}" if failing else "")


def co_author_line(spec: AgentSpec) -> str:
    if spec.backend == "claude":
        return "Co-authored-by: Claude <noreply@anthropic.com>"
    return "Co-authored-by: Codex <noreply@openai.com>"


def slug(text: str, limit: int = 40) -> str:
    text = re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "-", text)
    value = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return value[:limit].rstrip("-") or "task"


def pull_request_text(
    report: Mapping[str, object], task: Mapping[str, object], *, profile: Profile, repository: str,
    spec: AgentSpec, login: str, fields: Mapping[str, object],
) -> tuple[str, str]:
    """The title and body to open: the agent's, plus the lines every loop pull request carries."""

    title = " ".join(str(report.get("pr_title") or "").split())[:100]
    if not title:
        names = declarations(task)
        title = f"Prove {names[0].rsplit('.', 1)[-1]}" if names else f"Formalize {task.get('title') or task_id(task)}"
    body = str(report.get("pr_body") or report.get("summary") or "").strip()
    article = str(task.get("article_id") or "")
    lines = [line for line in (f"Tasks: {article}" if article else "", *profile.body_lines) if line]
    lines.append(f"Autoform project: {repository}/{profile.blueprint}")
    disclosure = (
        f"Opened by `autoform work`, AutoformBot's unattended worker loop, for {login}; "
        # The model is left out: an operator's model id can name a private deployment.
        f"the change was written by {'Claude Code' if spec.backend == 'claude' else 'Codex'}"
        " and checked by the loop before it was pushed."
    )
    tail = "\n\n" + "\n".join(lines) + "\n\n---\n" + disclosure + "\n" + marker(fields) + "\n"
    body = body[: _MAX_BODY - len(tail)].rstrip() + tail
    return title, body


class Worker:
    def __init__(self, settings: Settings, profile: Profile, state: State, github: GitHub,
                 runner: AgentRunner | None = None, *, env: Mapping[str, str] | None = None,
                 rng: random.Random | None = None, sleep=time.sleep) -> None:
        self.s = settings
        self.profile = profile
        self.state = state
        self.github = github
        self.env = dict(os.environ if env is None else env)
        # Three roots. `loop` is the loop's own and is never bound writable into a sandbox; `agent` and
        # `checks` are, and each is recreated before the run that uses it (see work_loop.workspace).
        scratch = state.worker_dir() / "loop"
        scratch.mkdir(parents=True, exist_ok=True)
        self.scratch = scratch
        self.agent_dir = state.worker_dir() / "agent"
        self.checks_dir = state.worker_dir() / "checks"
        path = os.pathsep.join([str(Path(sys.executable).parent), self.env.get("PATH", "")])
        self.agent_env = {**self.env, "PATH": path}
        # The checks run the change's own code, so they see no credential and a home of their own
        # (agents.check_env); the agent keeps its own login and nothing else (agents.backend_env).
        self.check_env = check_env(self.agent_env, scratch=scratch, checkout=settings.checkout,
                                   home_root=self.checks_dir)
        self.runner = runner or AgentRunner(env=self.agent_env, scratch=scratch, checkout=settings.checkout,
                                            home_root=self.agent_dir, prepare=self.prepare_agent_dir,
                                            reap=self.reap,
                                            extra_args=settings.agent_args,
                                            extra_env=settings.agent_env_extra, price=settings.price)
        self.worktree = state.worker_dir() / "worktree"
        self.box = self.checks_sandbox()
        if hasattr(self.runner, "box"):
            self.runner.box = self.agent_sandbox()
        #: Whether this process is a child subreaper, so that everything a sandboxed run leaves behind
        #: reparents to it and :meth:`reap` can stop it. The command sets it (`work run`); making a worker
        #: does not, since that would change how the whole process raises its children.
        self.subreaper = False
        self.board = ClaimBoard(settings.claims_repo, settings.worker_id,
                                state.root / "claims-scratch" / settings.worker_id,
                                host=settings.worker_id.rsplit("-w", 1)[0])
        self._pushed = False
        self.rng = rng or random.Random()
        self.sleep = sleep
        self.stopping = threading.Event()
        self.stop_reason = ""
        self.failures = 0
        # Who this worker is in public markers: its login and state directory, never the machine.
        self.site = settings.worker_id.rsplit("-w", 1)[0]
        # The draft pull request claiming the task of the author attempt under way, if any.
        self._draft: dict[str, object] | None = None
        self._teams: dict[str, bool | None] = {}
        # Pull requests the review job found it may not review, by number: the head then, and until when.
        self._ineligible: dict[int, tuple[str, float]] = {}
        # Claimed pull requests with nothing due, by number: not read again until then.
        self._quiet: dict[int, float] = {}
        self._taken_at = ""
        self._issue_claims: dict[str, list[str]] = {}
        self._paths: list[str] = []
        self._required: tuple[float, frozenset[tuple[str, int | None]]] = (0.0, frozenset())
        self._base_failures: dict[str, tuple[float, frozenset[tuple[str, str]]]] = {}

    # ---------------------------------------------------------------- the loop

    def request_stop(self, reason: str) -> None:
        self.stop_reason = self.stop_reason or reason
        self.stopping.set()
        self.runner.stop()

    def install_signal_handlers(self) -> None:
        def handler(signum: int, frame: object) -> None:
            self.request_stop(f"signal {signal.Signals(signum).name}")

        signal.signal(signal.SIGINT, handler)
        signal.signal(signal.SIGTERM, handler)

    def run(self) -> int:
        self.state.event("worker-start", agent=self.s.agent.label, loop=self.s.loop, dry_run=self.s.dry_run,
                         host=socket.gethostname(), pid=os.getpid(),
                         # What confines the checks and the agent, and each opt-out the operator passed.
                         checks_sandbox=self.box.kind or "none", agent_sandbox=self.agent_sandbox().kind or "none",
                         unconfined_checks=self.s.unconfined_checks, unconfined_agent=self.s.unconfined_agent,
                         allow_unrecorded_heads=self.s.allow_unrecorded_heads)
        if not self.s.dry_run and "author" in self.s.jobs:
            self.release_stale_claims()
        status = 0
        while True:
            reason = self.should_stop()
            if reason:
                self.state.event("worker-stop", reason=reason)
                print(f"autoform work: {self.s.worker_id} stopped: {reason}", flush=True)
                return status
            try:
                result = self.round()
            except Stopped:
                continue
            except (GitHubError, GitError, TaskError, ClaimTransportError, WorkerError, OSError) as error:
                result = {"phase": "error", "outcome": "error", "error": str(error)[-2000:]}
                status = 1
            if result.get("outcome") in FAILED_OUTCOMES:
                self.failures += 1
            elif result.get("outcome") in PRODUCTIVE_OUTCOMES:
                self.failures = 0
            self.state.event("round", **result)
            print(f"autoform work: {self.s.worker_id}: {json.dumps(result, sort_keys=True, default=str)[:600]}", flush=True)
            if result.get("outcome") in ("done", "nothing-left"):
                self.state.event("worker-stop", reason=str(result.get("outcome")))
                return 0
            if not self.s.loop:
                return status if result.get("phase") != "error" else 1
            pause = self.s.idle_seconds if result.get("phase") in ("idle", "error") else 5.0
            self.stopping.wait(pause)

    def should_stop(self) -> str:
        if self.stopping.is_set():
            return self.stop_reason or "stop requested"
        stop = self.state.stop_file()
        if stop is not None:
            return f"{stop} exists"
        if self.s.budget is not None and self.state.spent(run=self.s.run_id) >= self.s.budget:
            return f"the budget of ${self.s.budget:g} is spent"
        halted = self.state.root / f"budget-stop-{self.s.run_id}"
        if halted.is_file():
            return halted.read_text(encoding="utf-8").strip() or "the run's budget cannot be kept"
        if self.s.max_hours is not None and time.time() - self.s.started >= self.s.max_hours * 3600:
            return f"ran {self.s.max_hours:g} hours"
        if self.failures >= self.s.max_failures:
            return f"{self.failures} rounds in a row failed"
        return ""

    @property
    def queueing(self) -> bool:
        return bool(self.profile.merge_check) and "queue" in self.s.jobs

    @property
    def reviewing(self) -> bool:
        # A review agent runs with no local tools, which only Claude Code can be held to.
        return bool(self.profile.review_guide) and "review" in self.s.jobs and self.s.agent.backend == "claude"

    def round(self) -> dict[str, object]:
        """The first job that applies, of those ``--only`` and ``--skip`` leave: fix one of the loop's pull
        requests, queue one, review someone else's, or author a new task. Each job writes only for itself, nothing
        is written in a dry run: one job per round."""

        jobs, live = self.s.jobs, not self.s.dry_run
        authoring = live and "author" in jobs
        # Claim-board writes, recoveries and closing drafts are the author job's.
        if authoring:
            self.retry_releases()
            result = self.recover_pending()
            if result is not None:
                return result
        prs = self.loop_pull_requests(record=authoring)
        if live:
            result = self.tend_drafts() if authoring else None
            if result is None and "fix" in jobs:
                result = self.maintain(prs)
            if result is None and self.queueing:
                result = self.queue(prs)
            if result is not None:
                return result
        if self.should_stop():
            return {"phase": "idle", "outcome": "stopping"}
        if self.reviewing and not self.backing_off():
            result = self.review()
            if result is not None:
                return result
        if "author" not in jobs:
            return {"phase": "idle", "outcome": "idle"}
        if self.s.max_attempts is not None and self.state.attempts(run=self.s.run_id) >= self.s.max_attempts:
            # A pull request the queue job looks after is followed until it merges.
            open_work = [pr for pr in prs if not self.state.pr_record(int(pr["number"])).get("parked")
                         and (self.queueing or self.state.pr_record(int(pr["number"])).get("ready_head") != pr["head"])]
            # A pushed branch still waiting for its pull request is work too: its claim is held until then.
            pending = self.pending_records()
            if self.s.loop and (open_work or pending):
                return {"phase": "idle", "outcome": "following", "open": len(open_work), "pending": len(pending)}
            return {"phase": "idle", "outcome": "done", "reason": f"{self.s.max_attempts} attempts made"}
        if self.capacity_used(prs) >= self.s.max_open_prs:
            return {"phase": "idle", "outcome": "backpressure", "open": len(prs)}
        if self.backing_off():
            return {"phase": "idle", "outcome": "rate-limit backoff"}
        return self.author(prs)

    # ---------------------------------------------------------------- the dashboard

    def plan(self) -> dict[str, object]:
        """What each job would do now, and the action each loop pull request waits for, reading only."""

        prs = self.loop_pull_requests(max_age=0)
        required = self.required_checks()
        rows: list[dict[str, object]] = []
        fix: list[dict[str, object]] = []
        queue: list[dict[str, object]] = []
        for pr in prs:
            number = int(pr["number"])
            record = self.state.pr_record(number)
            if record.get("draft_claim") and not record.get("published"):
                proof = (record.get("handin") or {}).get("proof")  # type: ignore[union-attr]
                action = "operator" if record.get("needs_operator") else "draft"
                reason = str(record.get("needs_operator") or (
                    f"proof on the draft, waiting: {record.get('waiting_for') or 'the final check'}"
                    if proof and pr.get("head") == proof else "claims a task for an attempt"))
            else:
                decided = self.decide(pr, record, required)
                action, reason = decided.kind, decided.reason
                last = record.get("queue_run") or {}
                if record.get("queued_head") == pr.get("head") and not pr.get("in_merge_queue"):
                    action, reason = "operator", "it left the merge queue unmerged at this head: a new head or you decide"
                elif action == "ready" and self.profile.merge_check and self.queue_due(pr, record, required):
                    action, reason = "queue", "merge-ready: the queue job checks it next"
                elif action == "ready" and last.get("head") == pr.get("head"):  # type: ignore[union-attr]
                    reason += f"; the merge check said: {str(last.get('report') or last.get('status'))[:200]}"  # type: ignore[union-attr]
            row = {"number": number, "url": pr.get("url"), "title": pr.get("title"), "head": pr.get("head"),
                   "action": action, "reason": reason, "in_merge_queue": bool(pr.get("in_merge_queue"))}
            rows.append(row)
            if action in ("human", "merge-base", "fix-review", "fix-ci", "park"):
                fix.append(row)
            elif action == "queue":
                queue.append(row)

        def first(items: Sequence[Mapping[str, object]], idle: str) -> str:
            return f"#{items[0]['number']} {items[0]['action']}: {items[0]['reason']}" if items else idle

        jobs: dict[str, dict[str, object]] = {
            "fix": {"enabled": True, "pull_requests": [row["number"] for row in fix],
                    "summary": first(fix, "nothing to fix")},
            "queue": {"enabled": bool(self.profile.merge_check), "pull_requests": [row["number"] for row in queue],
                      "summary": first(queue, "nothing to check") if self.profile.merge_check
                      else "off: the profile has no [merge] check"},
        }
        review: dict[str, object] = {"enabled": bool(self.profile.review_guide) and self.s.agent.backend == "claude",
                                     "claimed": [], "available": []}
        if not self.profile.review_guide:
            review["summary"] = "off: the profile has no [review] guide"
        elif self.s.agent.backend != "claude":
            review["summary"] = "off: a review needs Claude Code, which can run with web tools only; Codex cannot"
        else:
            try:
                claims, found = self.claimed(), self.review_candidates(max_age=0)
            except (GitHubError, GitError) as error:
                review["summary"] = f"unknown: {str(error)[:200]}"
            else:
                claimed = [int(record["number"]) for record in claims]  # type: ignore[call-overload]
                review.update(claimed=claimed, available=found)
                held = ", ".join(f"#{record['number']} by {record.get('worker') or 'a stopped worker'}"
                                 + (" (withdrawing its claim comment)" if record.get("withdraw") else "")
                                 for record in claims)
                review["summary"] = (
                    (f"claimed: {held} (one per worker slot, followed until it closes); " if claims else "")
                    + (f"next to claim: #{found[0]}, the oldest ready pull request nobody else engaged with"
                       if found else "nothing new to claim")
                )
        jobs["review"] = review
        author: dict[str, object] = {"enabled": True, "max_open_prs": self.s.max_open_prs}
        try:
            used = self.capacity_used(prs)
            tasks = self.task_list(max_age=0)
            own = {str(parse_marker(str(pr.get("body") or "")).get("task")) for pr in prs}
            pending = {str(data.get("task")) for data in self.pending_records(everyone=True)}
            skip = self.state.failed_recently() | self.claimed_by_others() | own | pending
            free = candidates(tasks.free, phases=self.s.phases, skip=skip, rng=self.rng, limit=None)
        except (TaskError, GitHubError, GitError, ClaimTransportError) as error:
            author["summary"] = f"unknown: {str(error)[:200]}"
        else:
            author.update(open=used, free=len(free), sample=[{"task": task_id(task), "title": task.get("title")}
                                                              for task in free[:5]])
            if used >= self.s.max_open_prs:
                author["summary"] = f"wait: {used} of {self.s.max_open_prs} open pull requests"
            elif not free:
                author["summary"] = f"no free task ({len(tasks.free)} free before this machine's skips)"
            else:
                draft = ", claimed with a draft pull request" if self.profile.pr_claim == "draft" else ""
                author["summary"] = (f"one of {len(free)} free tasks at random{draft} "
                                     f"({used} of {self.s.max_open_prs} open pull requests)")
        jobs["author"] = author
        return {"pull_requests": rows, "jobs": jobs}

    # ---------------------------------------------------------------- shared caches

    def cached(self, name: str, max_age: float, compute):
        path = self.state.root / "cache" / f"{name}.json"
        with self.state.lock(f"cache-{name}"):
            data = self.state.read_json(path)
            if isinstance(data, dict) and time.time() - float(data.get("at", 0)) < max_age:
                return data["value"]
            value = compute()
            self.state.write_json(path, {"at": time.time(), "value": value})
            return value

    def invalidate(self, name: str) -> None:
        (self.state.root / "cache" / f"{name}.json").unlink(missing_ok=True)

    def invalidate_pull_requests(self) -> None:
        self.invalidate(f"pull-requests-{self.s.login.lower()}")

    def loop_pull_requests(self, max_age: float = SNAPSHOT_SECONDS, *, record: bool = False) -> list[dict[str, object]]:
        """The loop's open pull requests on the repository, oldest first, from a snapshot shared by workers; with
        ``record``, closures are recorded and their claims released."""

        def fetch() -> list[dict[str, object]]:
            return self.github.open_pull_requests_by(self.s.repository, self.s.login)

        prs = [pr for pr in self.cached(f"pull-requests-{self.s.login.lower()}", max_age, fetch) if self.owns(pr)]
        if record:
            self.notice_closed(prs)
        return sorted(prs, key=lambda pr: parse_time(pr.get("created_at")))

    def owns(self, pr: Mapping[str, object]) -> bool:
        """Whether this worker tends ``pr``: the operator opened it with the loop's marker, against the base
        branch, from a branch under the prefix, or the profile's claim branches' prefix, on the repository this
        worker pushes to."""

        branch = str(pr.get("branch") or "")
        return (
            str(pr.get("author") or "").lower() == self.s.login.lower()
            and bool(parse_marker(str(pr.get("body") or "")).get("task"))
            and str(pr.get("base") or "") == self.s.base_branch
            and str(pr.get("head_repository") or "").lower() == self.s.push_repository.lower()
            and any(branch.startswith(prefix) for prefix in self.prefixes())
        )

    def prefixes(self) -> tuple[str, ...]:
        """The prefixes of the branches this worker pushes: its own, and the profile's claim branches'."""

        return tuple(dict.fromkeys(prefix for prefix in (self.s.branch_prefix, self.profile.claim_branch_prefix)
                                   if prefix))

    def prefix_of(self, branch: str) -> str:
        """The prefix that bounds a push to ``branch``: the claim branches' when it is one, else the worker's."""

        claim = self.profile.claim_branch_prefix
        return claim if claim and branch.startswith(claim) and branch != claim else self.s.branch_prefix

    def required_checks(self) -> frozenset[tuple[str, int | None]]:
        at, value = self._required
        if time.time() - at > 1800:
            value = self.github.required_checks(self.s.repository, self.s.base_branch)
            self._required = (time.time(), value)
        return value

    def base_failures(self, ref: str) -> frozenset[tuple[str, str]]:
        """Checks that failed on the base branch's tip, read again every ten minutes."""

        at, value = self._base_failures.get(ref, (0.0, frozenset()))
        if time.time() - at > 600:
            value = self.github.failed_checks_on(self.s.repository, ref)
            self._base_failures[ref] = (time.time(), value)
        return value

    def backing_off(self) -> bool:
        try:
            return time.time() < float((self.state.root / "backoff-until").read_text())
        except (OSError, ValueError):
            return False

    def back_off(self) -> None:
        (self.state.root / "backoff-until").write_text(str(time.time() + BACKOFF_SECONDS))
        self.state.event("backoff", seconds=BACKOFF_SECONDS)

    def fetch_base(self) -> str:
        with self.state.lock("git"):
            return gitops.fetch_branch(self.s.checkout, self.s.repository, self.s.base_branch, env=self.env)

    # ---------------------------------------------------------------- claims

    def board_for(self, owner: str, repository: str | None = None) -> ClaimBoard:
        # The board may be public: its leases name the worker, never this machine.
        repository = repository or self.s.claims_repo
        scratch = self.state.root / "claims-scratch" / owner / hashlib.sha1(str(repository).encode()).hexdigest()[:10]
        return ClaimBoard(repository, owner, scratch, host=owner.rsplit("-w", 1)[0])

    def claim_note(self, task: Mapping[str, object], **extra: object) -> str:
        return json.dumps({"worker": self.s.worker_id, "task": task_id(task), "since": utc_now(), **extra},
                          sort_keys=True)

    def release(self, target: str, reason: str, owner: str | None = None, pr: int | None = None,
                board_repository: str | None = None) -> bool:
        """Release a claim this worker holds or, for a pull request's claim, the worker that opened it holds.

        A release that fails or is refused is kept as an obligation and retried every round until the claim
        is gone; returns whether it is gone now.
        """

        if self.s.dry_run:
            return True
        owner = owner or self.s.worker_id
        repository = board_repository or str(self.s.claims_repo)
        same = owner == self.s.worker_id and repository == str(self.s.claims_repo)
        board = self.board if same else self.board_for(owner, repository)
        key = author_claim_key(target)
        tag = hashlib.sha1(json.dumps([self.origin(), repository, owner]).encode()).hexdigest()[:10]
        obligation = self.state.root / "releases" / f"{tag}-{key.replace('/', '__')}.json"
        # Written first, so that no crash between here and the release forgets it.
        self.state.write_json(obligation, {"target": target, "owner": owner, "reason": reason, "pr": pr,
                                           "board": repository, "at": utc_now(), **self.origin()})
        try:
            # True also when the claim is already gone; False when another owner holds it or the update lost a race.
            gone = board.release(key) or not any(lease.get("owner") == owner for lease in board.list([key]))
        except (ClaimTransportError, ValueError) as error:
            self.state.event("claim-release-failed", target=target, reason=reason, error=str(error)[-500:])
            gone = False
        else:
            self.state.event("released" if gone else "release-refused", target=target, reason=reason)
        if gone:
            obligation.unlink(missing_ok=True)
            if pr is not None:
                self.state.update_pr(pr, claim_released=True)
        self.invalidate("claims")
        return gone

    def retry_releases(self) -> None:
        for path in sorted((self.state.root / "releases").glob("*.json")):
            data = self.state.read_json(path, {})
            if isinstance(data, dict) and data.get("target") and self.mine(data):
                with self.state.try_lock("release-" + path.stem) as held:
                    if held:
                        number = data.get("pr")
                        self.release(str(data["target"]), str(data.get("reason") or "retried"),
                                     owner=str(data.get("owner") or "") or None,
                                     pr=number if isinstance(number, int) else None,
                                     board_repository=str(data.get("board") or "") or None)

    def release_stale_claims(self) -> None:
        """Release this worker's claims that name no pull request: a previous run stopped mid-attempt."""

        try:
            leases = self.board.list()
        except (ClaimTransportError, ValueError) as error:
            self.state.event("claim-list-failed", error=str(error)[-500:])
            return
        # A pushed branch's claim stays: recover_pending opens its pull request.
        pending = {str(data.get("claim")) for data in self.pending_records()}
        for lease in leases:
            if lease.get("owner") != self.s.worker_id or lease.get("_malformed"):
                continue
            try:
                note = json.loads(str(lease.get("note") or "{}"))
            except ValueError:
                note = {}
            if isinstance(note, dict) and not note.get("pr") and lease.get("target") and lease["target"] not in pending:
                self.release(str(lease["target"]), "left by a stopped run")

    def claimed_by_others(self) -> set[str]:
        def fetch() -> list[list[str]]:
            return sorted([str(lease.get("target")), str(lease.get("owner"))] for lease in self.board.list()
                          if lease.get("target"))

        try:
            leases = self.cached("claims", 120.0, fetch)
        except (ClaimTransportError, ValueError):
            return set()
        return {target for target, owner in leases if owner != self.s.worker_id}

    # ---------------------------------------------------------------- maintenance

    def notice_closed(self, open_prs: Sequence[Mapping[str, object]]) -> None:
        """Record loop pull requests that were merged or closed, and release their claims."""

        open_numbers = {int(pr["number"]) for pr in open_prs}
        for path in (self.state.root / "prs").glob("*.json"):
            record = self.state.read_json(path, {})
            if not isinstance(record, dict) or record.get("closed") or not isinstance(record.get("number"), int):
                continue
            if str(record.get("push_repository") or self.s.push_repository).lower() != self.s.push_repository.lower():
                continue
            number = int(record["number"])
            if number in open_numbers:
                continue
            with self.state.try_lock(f"pr-{number}") as held:
                if not held:
                    continue
                try:
                    pr = self.github.pull_request(self.s.repository, number)
                except GitHubError:
                    continue
                if pr.get("state") == "OPEN":
                    continue
                outcome = "merged" if pr.get("merged_at") else "closed"
                if record.get("claim") and not record.get("claim_released"):
                    # The release, or its obligation that later rounds retry, comes before the closure is recorded.
                    self.release(str(record["claim"]), f"pull request {outcome}", owner=record.get("worker"),
                                 pr=number, board_repository=record.get("claims_repo"))
                self.state.update_pr(number, closed=outcome, closed_at=utc_now())
                self.state.event("pr-" + outcome, pr=number, task=record.get("task"))

    def maintain(self, prs: Sequence[dict[str, object]]) -> dict[str, object] | None:
        """The fix job: the first fix a loop pull request needs; ``None`` when none needs one. A park notice, a
        claim released at merge-readiness or a repair ends the round."""

        required = self.required_checks()
        for pr in prs:
            number = int(pr["number"])
            record = self.state.pr_record(number)
            if record.get("draft_claim") and not record.get("published"):
                continue  # the author job's (tend_drafts)
            if record.get("pending_reply") and not record.get("parked"):
                with self.state.try_lock(f"pr-{number}") as held:
                    if held and self.state.pr_record(number).get("pending_reply"):
                        result = self.post_reply(number)
                        if result["outcome"] != "reply-pending":
                            return {"phase": "human", "pr": number, **result}
                continue
            action = self.decide(pr, record, required)
            if action.kind == "wait":
                continue
            with self.state.try_lock(f"pr-{number}") as held:
                if not held:
                    continue
                pr = self.github.pull_request(self.s.repository, number)
                if not self.owns(pr):
                    continue
                record = self.state.pr_record(number)
                action = self.decide(pr, record, required)
                if action.kind in ("wait", "closed"):
                    continue
                if action.kind == "ready":
                    if self.mark_ready(pr, record):
                        return {"phase": "ready", "pr": number, "outcome": "merge-ready"}
                    continue
                if action.kind == "park":
                    if self.park(pr, action.reason, public=action.reason):
                        return {"phase": "park", "pr": number, "outcome": "parked", "reason": action.reason}
                    continue
                result = self.repair(pr, record, action)
                self.invalidate_pull_requests()
                return result
        return None

    def changed(self, number: int, head: str, *, draft: bool = False) -> str:
        """Why a loop pull request is no longer as the worker read it, read again right before a write, or ``""``:
        closed, no longer the loop's, another head, another draft state, or in the merge queue."""

        return self.still(self.github.pull_request(self.s.repository, number), head, draft=draft)

    def still(self, pr: Mapping[str, object], head: str, *, draft: bool = False) -> str:
        """:meth:`changed` on a read already made."""

        if pr.get("state") != "OPEN":
            return "it was closed"
        if not self.owns(pr):
            return "it is no longer the loop's"
        if pr.get("head") != head:
            return f"its head moved to {pr.get('head')}"
        if bool(pr.get("draft")) != draft:
            return "it was marked ready for review" if draft else "it was converted to a draft"
        if pr.get("in_merge_queue"):
            return "it is in the merge queue"
        return ""

    # ---------------------------------------------------------------- queueing

    def queue(self, prs: Sequence[dict[str, object]]) -> dict[str, object] | None:
        """The queue job: run the project's read-only merge check on the first merge-ready loop pull request that
        is due and, for a fork's head that only a maintainer can queue, say so once; ``None`` when none is due.
        The loop never queues or dequeues."""

        required = self.required_checks()
        for pr in prs:
            number = int(pr["number"])
            record = self.state.pr_record(number)
            if pr.get("in_merge_queue"):
                # Kept so that a head which leaves the queue unmerged is never checked again (queue_due).
                if record.get("queued_head") != pr.get("head"):
                    self.state.update_pr(number, queued_head=pr.get("head"))
                continue
            if not self.queue_due(pr, record, required):
                continue
            with self.state.try_lock(f"pr-{number}") as held:
                if not held:
                    continue
                fresh = self.github.pull_request(self.s.repository, number)
                record = self.state.pr_record(number)
                if self.owns(fresh) and self.queue_due(fresh, record, required):
                    return self.queue_one(fresh)
        return None

    def queue_due(self, pr: Mapping[str, object], record: Mapping[str, object],
                  required: frozenset[tuple[str, int | None]]) -> bool:
        """Whether the queue job looks at ``pr`` now: merge-ready by the loop's rules and not queued, at a head that
        did not leave the merge queue unmerged (a new head or the operator clears that), and its head or reviews
        changed since the job last looked, or an hour passed."""

        if pr.get("state") != "OPEN" or pr.get("in_merge_queue") or record.get("parked"):
            return False
        if record.get("queued_head") == pr.get("head"):
            return False
        if self.decide(pr, record, required).kind != "ready":
            return False
        last = record.get("queue_run") or {}
        return (last.get("key") != self.queue_key(pr)  # type: ignore[union-attr]
                or time.time() - float(last.get("at") or 0) >= QUEUE_RETRY_SECONDS)  # type: ignore[union-attr]

    @staticmethod
    def queue_key(pr: Mapping[str, object]) -> str:
        """The head and the reviews of it: a new approval is a reason to check again."""

        reviews = sorted(str(review.get("id")) for review in pr.get("reviews") or []  # type: ignore[union-attr]
                         if review.get("commit") == pr.get("head"))
        return f"{pr.get('head')}:{','.join(reviews)}"

    def base_checkout(self) -> Path:
        """A clean checkout of the base branch's tip in the state directory, where the project's own commands run:
        never a copy a pull request or an agent changed. Hold the ``base-checkout`` lock while using it."""

        path = self.state.root / "base"
        tip = self.fetch_base()
        with self.state.lock("git"):
            gitops.ensure_worktree(self.s.checkout, path, tip)
        gitops.reset_worktree(path, tip)
        return path

    def project_env(self, *, token: bool) -> dict[str, str]:
        """The environment of the project's own commands: what a program needs to find its tools and the network,
        and, with ``token``, the GitHub token; nothing else of the operator's."""

        env = {name: value for name, value in self.env.items() if name in _PROJECT_VARIABLES}
        env["GIT_TERMINAL_PROMPT"] = "0"
        if token:
            try:
                env["GH_TOKEN"] = self.github.token()
            except GitHubError:
                pass
        return env

    def project_command(self, template: Sequence[str], pr: Mapping[str, object]):
        command = [part.replace("{number}", str(pr["number"])).replace("{head}", str(pr["head"])) for part in template]
        with self.state.lock("base-checkout"):
            return gitops.run_command(command, cwd=self.base_checkout(), env=self.project_env(token=True), timeout=3600)

    def publish_ok(self, *, base: str, head: str, metadata: Mapping[str, str],
                   public: Sequence[str]) -> tuple[bool, str]:
        """The profile's publication check, run from the base branch's copy, never one an agent could change."""

        with self.state.lock("base-checkout"):
            root = self.base_checkout() if self.profile.publish_check else self.s.checkout
            return verify.publish_check(root, profile=self.profile, base=base, head=head, metadata=metadata,
                                        scratch=self.scratch, env=self.project_env(token=False), public=public)

    def queue_one(self, pr: Mapping[str, object]) -> dict[str, object]:
        """Run the merge check on the head and, when only a maintainer can queue a fork's approved head, say so
        once on the pull request."""

        number, head = int(pr["number"]), str(pr["head"])
        out: dict[str, object] = {"phase": "queue", "pr": number, "head": head}
        assert self.profile.merge_check is not None
        done = self.project_command(self.profile.merge_check, pr)
        verdict = _merge_verdict(done.stdout, head)
        summary = _verdict_summary(verdict, done)
        ready = verdict is not None and verdict["ready"] is True and done.returncode == 0
        self.state.update_pr(number, queue_run={"key": self.queue_key(pr), "at": time.time(), "head": head,
                                                "status": done.returncode, "ready": ready, "report": summary})
        if verdict is None:
            return {**out, "outcome": "check-failed", "report": summary[-600:]}
        # Read again right before the comment: the reviews and the head must still be as the verdict saw them.
        fresh = self.github.pull_request(self.s.repository, number)
        approver = None if self.still(fresh, head) else self.handoff_approver(fresh, verdict)
        if approver is None or self.posted(fresh, handoff=head):
            return {**out, "outcome": "ready" if ready else "not-ready", "report": summary[-600:]}
        check = " ".join(part.replace("{number}", str(number)).replace("{head}", head)
                         for part in self.profile.merge_check)
        self.github.comment(self.s.repository, number, (
            f"This pull request comes from a fork, so its author cannot queue it. Its head `{head}` has an approval "
            f"from {approver}; a maintainer can run `{check}` and follow the fork hand-check procedure before "
            "queueing.\n\n"
            + marker({"handoff": head})))
        self.state.event("handed-off", pr=number, head=head, approver=approver)
        return {**out, "outcome": "handed-off", "report": summary[-600:]}

    def handoff_approver(self, pr: Mapping[str, object], verdict: Mapping[str, object]) -> str | None:
        """Who approved the head of a fork's pull request, when the merge check fails only on checks
        ``[merge] handoff`` names or marks as provenance checks (which a fork's runs cannot pass), and no change
        request stands; ``None`` otherwise, or when the read is incomplete."""

        source = str(pr.get("head_repository") or "").lower()
        if not pr.get("conversation_complete") or not source or source == self.s.repository.lower():
            return None  # complete reads of a fork only: an unknown head repository is no fork
        if not all(check["name"] in self.profile.merge_handoff or check.get("provenance_only") is True
                   for check in verdict["checks"] if not check["ok"]):
            return None
        latest: dict[str, Mapping[str, object]] = {}
        for review in sorted(pr.get("reviews") or [], key=lambda item: str(item.get("submitted_at") or "")):  # type: ignore[union-attr]
            if review.get("state") in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
                latest[str(review.get("author") or "").lower()] = review
        if any(review.get("state") == "CHANGES_REQUESTED" for review in latest.values()):
            return None
        author = str(pr.get("author") or "").lower()
        for login, review in latest.items():
            if (review.get("state") == "APPROVED" and review.get("commit") == pr.get("head") and login
                    and login not in (author, "ghost") and review.get("author_type") != "Bot"
                    and not login.endswith("[bot]")):
                return str(review.get("author"))
        return None

    def decide(self, pr: Mapping[str, object], record: Mapping[str, object],
               required: frozenset[str] | None) -> prstate.Action:
        return prstate.next_action(
            pr, record, required=required, review_bot=self.profile.review_bot,
            review_markers=self.profile.review_markers, review_checks=self.profile.review_checks,
            base_failures=self.base_failures(self.s.base_branch), max_repairs=self.s.max_repairs,
            max_merges=self.s.max_merges,
        )

    def mark_ready(self, pr: Mapping[str, object], record: Mapping[str, object]) -> bool:
        """Record a new merge-ready head and release the task's claim; whether that is new."""

        number = int(pr["number"])
        if record.get("ready_head") == pr.get("head"):
            return False
        self.state.update_pr(number, ready_head=pr.get("head"), ready_at=utc_now())
        self.state.event("merge-ready", pr=number, head=pr.get("head"), task=record.get("task"))
        claim = record.get("claim") or parse_marker(str(pr.get("body") or "")).get("claim")
        # The claim board is the author job's: without it, the claim is released when the pull request closes.
        if claim and not record.get("claim_released") and "author" in self.s.jobs:
            # Recorded as released only once it is; otherwise the obligation is retried every round.
            self.release(str(claim), "merge-ready; the open pull request is the public claim",
                         owner=record.get("worker"), pr=number, board_repository=record.get("claims_repo"))
        return True

    def posted(self, pr: Mapping[str, object], **fields: object) -> bool:
        """Whether the operator already posted a loop comment whose marker holds ``fields``: a write whose
        response was lost may have happened, and is not made twice."""

        for comment in pr.get("comments") or []:  # type: ignore[union-attr]
            if str(comment.get("author") or "").lower() != self.s.login.lower():
                continue
            found = parse_marker(str(comment.get("body") or ""))
            if found and all(found.get(key) == value for key, value in fields.items()):
                return True
        return False

    def answered_ids(self, pr: Mapping[str, object]) -> set[str]:
        """The comment ids the operator's loop replies on ``pr`` say they answer."""

        ids: set[str] = set()
        for comment in pr.get("comments") or []:  # type: ignore[union-attr]
            if str(comment.get("author") or "").lower() == self.s.login.lower():
                found = parse_marker(str(comment.get("body") or ""))
                if found.get("reply") and isinstance(found.get("to"), list):
                    ids.update(str(item) for item in found["to"])
        return ids

    def park(self, pr: Mapping[str, object], reason: str, public: str = "") -> bool:
        """Stop changing a pull request, saying so once in a comment; whether it is parked now. The comment gives
        ``public``, a fixed sentence or one made of GitHub's own check names, never ``reason``, which may quote
        local output. A pull request queued or changed since ``pr`` was read is not parked: the decision is
        dropped, and a later round looks at it afresh."""

        number = int(pr["number"])
        why = public or "it needs a decision or a repair the loop could not make"
        body = (
            f"The worker loop stopped changing this pull request: {why}. It needs a person now; "
            "the loop will not push to it again.\n\n" + marker({"parked": True})
        )
        if self.s.dry_run:
            return False
        fresh = self.github.pull_request(self.s.repository, number)
        if self.still(fresh, str(pr["head"])):
            self.state.event("park-dropped", pr=number, reason=reason[:300])
            return False
        if not self.posted(fresh, parked=True):
            self.github.comment(self.s.repository, number, body)
        self.state.update_pr(number, parked=reason, parked_at=utc_now())
        self.state.event("parked", pr=number, reason=reason)
        return True

    def repair(self, pr: dict[str, object], record: Mapping[str, object], action: prstate.Action) -> dict[str, object]:
        number = int(pr["number"])
        out: dict[str, object] = {"phase": action.kind, "pr": number, "reason": action.reason}
        head = str(pr["head"])
        push_url = gitops.remote_url(str(pr["head_repository"] or self.s.push_repository))
        with self.state.lock("git"):
            fetched = gitops.fetch_commit(self.s.checkout, push_url, str(pr["branch"]), env=self.env)
        if fetched != head:
            return {**out, "outcome": "moved", "detail": f"the branch is at {fetched}, GitHub said {head}"}
        known = self.pushed_heads(number, str(pr["branch"]))
        if known and head not in known:
            # Someone else pushed to the branch, or the operator did: the loop builds and runs what a head
            # holds, so it does not build one it did not write.
            reason = "its head is not a commit this loop pushed"
            return {**out, "outcome": "foreign-head" if self.park(pr, reason, public=reason) else "moved"}
        if not known:
            # No record of this pull request here (another machine's, or a state directory that was lost):
            # there is nothing to compare the head with, so it is a person's unless the operator said
            # otherwise with --allow-unrecorded-heads.
            self.state.event("head-unrecorded", pr=number, head=head, allowed=self.s.allow_unrecorded_heads)
            if not self.s.allow_unrecorded_heads:
                reason = "this worker has no record of pushing its head"
                return {**out, "outcome": "unrecorded-head" if self.park(pr, reason, public=reason) else "moved"}
        base_tip = self.fetch_base()
        self.ensure_worktree(base_tip)
        # The statements are read on the base the change is diffed against: the base tip after a merge of it,
        # else where the branch left the base.
        base = base_tip if action.kind == "merge-base" else gitops.merge_base(self.s.checkout, head, base_tip)
        targets, problem = self.targets_at(pr, record, base)
        if problem:
            parked = self.park(pr, problem, public="the base branch no longer has this task's wanted statement as it was")
            return {**out, "outcome": "parked" if parked else "moved", "reason": problem}
        gitops.reset_worktree(self.worktree, head)
        self.prepare_lake()
        handled_key = {"merge-base": f"merge:{head}", "fix-ci": f"ci:{head}"}.get(action.kind)
        if action.kind == "fix-review":
            handled_key = str((action.data or {}).get("id"))  # type: ignore[union-attr]
        values = self.pr_values(pr, record)
        if action.kind == "merge-base":
            merged = gitops.git(self.worktree, "merge", "--no-ff", "--no-commit", base_tip, check=False)
            report: dict[str, object] = {"status": "done"}
            if merged.returncode != 0:
                usage, report = self.agent_round("merge_base.md", {**values, "base": base_tip}, label=f"merge-{number}")
                out["usage"] = usage.as_dict()
                if usage.rate_limited:
                    self.back_off()
                    return {**out, "outcome": "rate-limited"}
            self.state.update_pr(number, inc_merges=1)
            if report.get("status") == "obsolete":
                reason = "the base branch now proves or removes this task's declarations; close it"
                return {**out, "outcome": "obsolete" if self.park(pr, reason, public=reason) else "moved"}
            if report.get("status") != "done":
                self.state.update_pr(number, add_handled=[handled_key])
                return {**out, "outcome": str(report.get("status") or "failed"), "notes": report.get("notes")}
            return {**out, **self.finish(pr, record, base, targets, f"Merge {self.s.base_branch} into {pr['branch']}",
                                         handled_key)}
        if action.kind == "fix-review":
            review = action.data or {}
            findings = self.review_text(pr, review)  # type: ignore[arg-type]
            prompt, values = "fix_review.md", {**values, "findings": findings}
        elif action.kind == "fix-ci":
            prompt, values = "fix_ci.md", {**values, "findings": self.ci_text(pr, action.data or [])}  # type: ignore[arg-type]
        else:
            people = action.data or []
            # Comments a reply already answers (one whose response was lost, say) are not answered again.
            answered = self.answered_ids(pr) & {str(comment.get("id")) for comment in people}  # type: ignore[union-attr]
            if answered:
                self.state.update_pr(number, add_handled=sorted(answered))
            people = [comment for comment in people if str(comment.get("id")) not in answered]  # type: ignore[union-attr]
            ids = [str(comment.get("id")) for comment in people]  # type: ignore[union-attr]
            if not people:
                return {**out, "outcome": "answered", "comments": sorted(answered)}
            prompt, values = "human.md", {**values, "findings": self.comments_text(people)}  # type: ignore[arg-type]
            handled_key = None
            out["comments"] = ids
        usage, report = self.agent_round(prompt, values, label=f"{action.kind}-{number}")
        out["usage"] = usage.as_dict()
        if usage.rate_limited:
            self.back_off()
            return {**out, "outcome": "rate-limited"}
        status = str(report.get("status") or "failed")
        changed = bool(gitops.git(self.worktree, "status", "--porcelain").stdout.strip())
        if action.kind == "human":
            # The comments count as handled only once answered, or once the pull request is durably parked.
            ids = list(out["comments"])  # type: ignore[call-overload]

            def park_for(reason: str, public: str) -> dict[str, object]:
                if not self.park(pr, reason, public=public):
                    return {**out, "outcome": "moved"}  # the comments wait for a fresh decision
                self.state.update_pr(number, add_handled=ids)
                return {**out, "outcome": "parked"}

            reply = str(report.get("reply") or "").strip()
            if status not in ("done", "reply") or (status == "reply" and not reply):
                return park_for("a person's comment needs a person: " + str(report.get("notes") or status)[:300],
                                "a comment asks for something the loop leaves to a person")
            if not self.sendable(reply):
                return park_for(WITHHELD, WITHHELD)
            head_now = head
            if status == "done" and changed:
                result = self.finish(pr, record, base, targets,
                                     str(report.get("commit_message") or "Address review comments"), None)
                if result.get("outcome") == "moved":
                    return {**out, **result}  # a later round answers on the new state
                if result.get("outcome") != "pushed":
                    return {**park_for(f"a change a person asked for did not pass: {result.get('outcome')}",
                                       "a change a comment asks for did not pass the loop's checks"), **result,
                            "outcome": "parked"}
                head_now = str(result["head"])
            if reply:
                # Kept until it is posted, keyed to the head it answers on: a later round posts it without the agent.
                self.state.update_pr(number, pending_reply={"head": head_now, "text": reply, "to": sorted(ids)})
                return {**out, **self.post_reply(number, just_pushed=True)}
            self.state.update_pr(number, add_handled=ids)
            return {**out, "outcome": "answered"}
        self.state.update_pr(number, inc_repairs=1)
        if status != "done":
            self.state.update_pr(number, add_handled=[handled_key])
            return {**out, "outcome": status, "notes": str(report.get("notes") or "")[:1000]}
        if not changed:
            contested = report.get("contested") or []
            if action.kind == "fix-review" and contested:
                lines = [f"- **{item.get('finding')}**: {item.get('reason')}" for item in contested if isinstance(item, dict)]
                text = "Checked the review's findings; no change made:\n\n" + "\n".join(lines)
                sent = self.reply(pr, text, review=str(handled_key)) if self.sendable(text) else False
                if sent is None:
                    return {**out, "outcome": "moved"}
                if not sent:
                    why = WITHHELD if not self.sendable(text) else \
                        "a reply the loop wrote did not pass the repository's publication check"
                    if not self.park(pr, "the reply contesting the review was withheld", public=why):
                        return {**out, "outcome": "moved"}
                    self.state.update_pr(number, add_handled=[handled_key])
                    return {**out, "outcome": "parked"}
            self.state.update_pr(number, add_handled=[handled_key])
            return {**out, "outcome": "contested" if contested else "no-change"}
        return {**out, **self.finish(pr, record, base, targets,
                                     str(report.get("commit_message") or "Address review findings"), handled_key)}

    def pushed_heads(self, number: int, branch: str) -> set[str]:
        """Every head this state directory recorded the loop pushing for a pull request: the one its record
        holds and the ``pushed`` events for its number or its branch. Empty when it knows nothing of it,
        which a pull request opened on another machine, or a state directory that was lost, both give."""

        record = self.state.pr_record(number)
        if not record.get("opened_at") and not record.get("pushed_head"):
            return set()
        found = {str(record.get("pushed_head") or "")}
        for row in self.state.events(event="pushed"):
            if row.get("pr") == number or (branch and row.get("branch") == branch):
                found.add(str(row.get("head") or ""))
        return {sha for sha in found if sha}

    def finish(self, pr: Mapping[str, object], record: Mapping[str, object], base: str,
               targets: dict[str, dict[str, object]] | None, message: str, handled_key: str | None) -> dict[str, object]:
        """Verify, commit and push a repair of a loop pull request, diffed against ``base``."""

        number = int(pr["number"])
        check = self.verify_change(base, targets, str(record.get("phase") or "proof"))
        if not check.ok:
            if handled_key:
                self.state.update_pr(number, add_handled=[handled_key])
            return {"outcome": "verify-failed", "verify": check.brief(), "failed": check.failures()[:3]}
        sha = gitops.commit(self.worktree, message.strip().splitlines()[0][:200] or "Update", author=self.s.author,
                            tree=check.tree)
        ok, detail = self.publish_ok(base=base, head=sha, metadata={"branch": str(pr["branch"])},
                                     public=(base, str(pr["head"])))
        if not ok:
            if handled_key:
                self.state.update_pr(number, add_handled=[handled_key])
            return {"outcome": "publish-check-failed", "detail": detail[-2000:]}
        if self.s.dry_run:
            return {"outcome": "dry-run", "head": sha}
        protected = self.protected()
        # Read again right before the push: someone may have queued the head meanwhile, and a push would take it
        # out of the queue. The lease keeps the branch, but GitHub has no condition that makes "not queued" and
        # the push one step: an entry in the moment between this read and the push still loses its place.
        problem = self.changed(number, str(pr["head"]))
        if problem:
            return {"outcome": "moved", "detail": problem}
        gitops.safe_push(self.worktree, url=gitops.remote_url(str(pr["head_repository"] or self.s.push_repository)),
                         commit_sha=sha, branch=str(pr["branch"]), old=str(pr["head"]),
                         prefix=self.prefix_of(str(pr["branch"])),
                         protected=protected, gh=self.github.gh, env=self.env)
        self.state.update_pr(number, pushed_head=sha)
        if handled_key:
            self.state.update_pr(number, add_handled=[handled_key])
        self.state.event("pushed", pr=number, branch=pr["branch"], head=sha)
        return {"outcome": "pushed", "head": sha, "verify": check.brief()}

    def reply(self, pr: Mapping[str, object], text: str, **about: object) -> bool | None:
        """Post an agent-written reply once it passes the publication check; whether it is on the pull request,
        ``None`` when the pull request changed meanwhile (the reply waits for a later round).

        ``about`` (the comments or review it answers) goes into its marker, so a reply whose response was lost
        is found rather than posted twice.
        """

        if self.posted(pr, reply=True, **about):
            return True
        ok, detail = self.publish_ok(base=str(pr["head"]), head=str(pr["head"]), metadata={"body": text},
                                     public=(str(pr["head"]),))
        if not ok:
            self.state.event("reply-withheld", pr=pr["number"], detail=detail[-1000:])
            return False
        if self.s.dry_run:
            return True
        # One last read, right before the post: the pull request as it was, and the reply not on it already.
        fresh = self.github.pull_request(self.s.repository, int(pr["number"]))
        if self.still(fresh, str(pr["head"])):
            return None
        if self.posted(fresh, reply=True, **about):
            return True
        if not fresh.get("conversation_complete"):
            return None  # the reply may be on it beyond what one read shows
        self.github.comment(self.s.repository, int(pr["number"]), text + "\n\n" + marker({"reply": True, **about}))
        return True

    @staticmethod
    def sendable(text: str) -> bool:
        """Whether the outgoing-text filter lets ``text`` out."""

        try:
            refuse_secrets(text)
        except SecretError:
            return False
        return True

    def post_reply(self, number: int, *, just_pushed: bool = False) -> dict[str, object]:
        """Post the pending reply to a person on a fresh read, only at the head it answers on; mark the comments
        it answers handled once it is posted."""

        pending = self.state.pr_record(number).get("pending_reply") or {}
        pr = self.github.pull_request(self.s.repository, number)
        if pr.get("head") != pending.get("head") or pr.get("state") != "OPEN" or not self.owns(pr):  # type: ignore[union-attr]
            if just_pushed and pr.get("state") == "OPEN":
                return {"outcome": "reply-pending"}  # GitHub may not show the push yet
            # Another head, or no longer the loop's: the comments wait for a fresh answer on the new state.
            self.state.update_pr(number, pending_reply=None)
            return {"outcome": "moved"}
        sent = self.reply(pr, str(pending["text"]), to=list(pending.get("to") or []))  # type: ignore[index, union-attr]
        if sent is None:
            return {"outcome": "reply-pending"}
        self.state.update_pr(number, pending_reply=None)
        if not sent:
            if not self.park(pr, "the reply to a person did not pass the publication check",
                             public="a reply the loop wrote did not pass the repository's publication check"):
                return {"outcome": "moved"}
            self.state.update_pr(number, add_handled=list(pending.get("to") or []))  # type: ignore[union-attr]
            return {"outcome": "parked"}
        self.state.update_pr(number, add_handled=list(pending.get("to") or []))  # type: ignore[union-attr]
        return {"outcome": "answered"}

    def pr_values(self, pr: Mapping[str, object], record: Mapping[str, object]) -> dict[str, str]:
        block = f"#{pr['number']}: {pr['title']}\nBranch: {pr['branch']}\n\n{pr.get('body') or ''}"
        return {"number": str(pr["number"]), "head": str(pr["head"]), "pr_block": block[:20000]}

    def review_text(self, pr: Mapping[str, object], review: Mapping[str, object]) -> str:
        lines = [str(review.get("body") or "")]
        for comment in pr.get("comments") or []:  # type: ignore[union-attr]
            if comment.get("kind") == "line" and comment.get("review") == review.get("id"):
                lines.append(f"\n### On `{comment.get('path')}` line {comment.get('line')}\n\n{comment.get('body')}")
        return "\n".join(lines)[:30000]

    def ci_text(self, pr: Mapping[str, object], failing: Sequence[str]) -> str:
        chunks = []
        for key, check in prstate.latest_checks(pr).items():
            if prstate.check_label(key) not in failing:
                continue
            log = ""
            job = re.search(r"/job/(\d+)", str(check.get("url") or ""))
            if job:
                text = self.github.job_log(self.s.repository, job.group(1))
                errors = [line for line in text.splitlines() if re.search(r"error|fail|✖", line, re.IGNORECASE)]
                log = "\n".join(errors[-80:]) + "\n--- last lines ---\n" + "\n".join(text.splitlines()[-60:])
            chunks.append(f"### {prstate.check_label(key)}: {check.get('conclusion')} ({check.get('url')})\n{log}")
        return "\n\n".join(chunks)[-30000:]

    @staticmethod
    def comments_text(comments: Sequence[Mapping[str, object]]) -> str:
        return "\n\n".join(
            f"### {comment.get('kind')} by @{comment.get('author')} at {comment.get('created_at')}"
            + (f" on `{comment.get('path')}`" if comment.get("path") else "")
            + f"\n\n{comment.get('body')}"
            for comment in comments
        )[:30000]

    # ---------------------------------------------------------------- reviewing

    @property
    def review_root(self) -> Path:
        """This login's review records for this repository: one state directory can serve several of either."""

        return self.state.root / "reviews" / self.s.repository.lower().replace("/", "__") / self.s.login.lower()

    def review_record(self, number: int) -> dict[str, object]:
        record = self.state.read_json(self.review_root / f"{number}.json", {})
        return record if isinstance(record, dict) else {}

    def update_review(self, number: int, **fields: object) -> dict[str, object]:
        with self.state.lock(f"review-record-{number}"):
            record = {**self.review_record(number), "number": number, "repository": self.s.repository,
                      "login": self.s.login, **fields}
            self.state.write_json(self.review_root / f"{number}.json", record)
            return record

    def claimed(self) -> list[dict[str, object]]:
        """The open review claims of this login in this repository, oldest first, each with the worker slot that
        holds it."""

        records = [self.state.read_json(path, {}) for path in self.review_root.glob("*.json")]
        live = [record for record in records if isinstance(record, dict) and isinstance(record.get("number"), int)
                and record.get("claimed_at") and not record.get("closed") and not record.get("stopped")]
        return sorted(live, key=lambda record: str(record["claimed_at"]))

    def slot_claim(self) -> int | None:
        """The pull request whose review this worker slot holds, or ``None``. A claim stays with its slot: the
        next worker that runs in that slot follows it."""

        return next((int(record["number"]) for record in self.claimed()  # type: ignore[call-overload]
                     if record.get("worker") == self.s.worker_id), None)

    def review(self) -> dict[str, object] | None:
        """The review job. A worker slot holds one review claim at a time, as a reviewer works on nothing else
        meanwhile: it follows that pull request, reviewing a new head or answering its author, until it closes
        (or this login commits to it), and only then claims the oldest pull request nobody but its author and
        bots has engaged with. ``None`` when there is nothing to do."""

        number = self.slot_claim()
        if number is not None:
            if self._quiet.get(number, 0.0) > time.time():
                return None
            with self.state.try_lock(f"review-{number}") as held:
                result = self.review_claimed(number) if held else None
            if result is not None:
                return result
            if self.slot_claim() == number:
                self._quiet[number] = time.time() + QUIET_SECONDS
                return None
        for number in self.review_candidates():
            with self.state.try_lock(f"review-{number}") as held:
                result = self.review_new(number) if held else None
            if result is not None:
                return result
        return None

    def claim_of(self, pr: Mapping[str, object]) -> Mapping[str, object] | None:
        """This login's review claim comment on ``pr``, from any of the state directory's worker slots."""

        for comment in pr.get("comments") or []:  # type: ignore[union-attr]
            found = parse_marker(comment.get("body"))
            if (comment.get("kind") == "comment" and str(comment.get("author") or "").lower() == self.s.login.lower()
                    and found.get("review") == "claim" and found.get("site") == self.site):
                return comment
        return None

    def review_candidates(self, limit: int = 5, max_age: float = TASKS_SECONDS) -> list[int]:
        """Up to ``limit`` pull requests, oldest first, that a paged GitHub search (shared by the workers of the
        state directory for ten minutes) shows nobody but their author and bots has engaged with, that this login
        has no record of, and that this worker has not just found it may not review at their head."""

        def fetch() -> list[list[object]]:
            query = (f"repo:{self.s.repository} is:pr is:open draft:false base:{self.s.base_branch} review:none "
                     f"-author:{self.s.login} sort:created-asc")
            return [[int(node["number"]), str(node.get("headRefOid") or "")]  # type: ignore[call-overload]
                    for node in self.github.search_pull_requests(query)
                    if not search_problem(node, login=self.s.login, max_lines=self.profile.review_max_lines)]

        found = self.cached(f"review-search-{self.s.login.lower()}", max_age, fetch)
        known = {int(path.stem) for path in self.review_root.glob("*.json") if path.stem.isdigit()}
        now, out = time.time(), []
        for number, head in found:
            head_then, until = self._ineligible.get(int(number), ("", 0.0))
            if int(number) in known or (head_then == head and until > now):
                continue
            out.append(int(number))
            if len(out) >= limit:
                break
        return out

    def review_problem(self, pr: Mapping[str, object], *, claimed: bool) -> str:
        return pick_problem(pr, login=self.s.login, base=self.s.base_branch, max_lines=self.profile.review_max_lines,
                            required=self.required_checks(), claimed=claimed)

    def skip_review(self, pr: Mapping[str, object], why: str) -> None:
        self._ineligible[int(pr["number"])] = (str(pr.get("head") or ""), time.time() + INELIGIBLE_SECONDS)
        self.state.event("review-skipped", pr=pr["number"], head=pr.get("head"), reason=why[:300])

    def review_new(self, number: int) -> dict[str, object] | None:
        """Claim the review of a pull request nobody but its author and bots has engaged with, and review it."""

        pr = self.github.pull_request(self.s.repository, number)
        problem = self.review_problem(pr, claimed=False) or self.change_problem(pr)
        if not problem:
            material = self.material(pr, self._paths)
            problem = "" if isinstance(material, tuple) else "its head moved" if material == "moved" else material
        if problem:
            self.skip_review(pr, problem)
            return None
        if self.s.dry_run:
            return self.review_head(pr, {}, mode="review", to="")
        # Read again right before the claim: the same head, and still free to review.
        fresh = self.github.pull_request(self.s.repository, number)
        problem = "its head moved" if fresh.get("head") != pr.get("head") else self.review_problem(fresh, claimed=False)
        if problem:
            self.skip_review(fresh, problem)
            return None
        # Recorded before the claim goes out: from here this worker slot treats the review as its own.
        self.update_review(number, claimed_at=utc_now(), claim_head=pr["head"], worker=self.s.worker_id)
        if self.claim_of(fresh) is None:
            posted = self.github.comment(self.s.repository, number,
                                         f"{self.profile.review_claim.strip()}\n\nWorker: `{self.s.worker_id}`.\n\n"
                                         + marker({"review": "claim", "site": self.site, "worker": self.s.worker_id}))
            if posted:
                self.update_review(number, claim_comment=posted)
        lost = self.settle_claim(self.github.pull_request(self.s.repository, number))
        if lost is not None:
            return lost
        self.state.event("review-claimed", pr=number)
        # The review itself starts over on a fresh read, as for any claimed pull request.
        return self.review_claimed(number) or {"phase": "review", "pr": number, "outcome": "claimed"}

    def settle_claim(self, pr: Mapping[str, object]) -> dict[str, object] | None:
        """Hold this login's claim on ``pr`` to the first-claim rule on a complete read: ``None`` while it stands;
        otherwise the claim is withdrawn (deleted when anyone but the author and bots took part first or at the
        same time, or the read is incomplete), the record closed, and the outcome returned."""

        number = int(pr["number"])
        out: dict[str, object] = {"phase": "review", "pr": number}
        claim = self.claim_of(pr)
        if claim is None and pr.get("conversation_complete"):
            self.update_review(number, closed="withdrawn")
            self.state.event("review-claim-gone", pr=number)
            return {**out, "outcome": "claim-gone"}
        at = str((claim or {}).get("created_at") or "")
        ignore = {str(pr.get("author") or "").lower(), self.s.login.lower()}
        entries = [(str(item.get("created_at") or ""), str(item.get("author") or ""))
                   for item in pr.get("comments") or [] if not item.get("bot")]  # type: ignore[union-attr]
        entries += [(str(item.get("submitted_at") or ""), str(item.get("author") or ""))
                    for item in pr.get("reviews") or []  # type: ignore[union-attr]
                    if item.get("author_type") != "Bot" and not str(item.get("author") or "").endswith("[bot]")]
        earlier = sorted(who for when, who in entries if who.lower() not in ignore and when <= at)
        if claim is not None and pr.get("conversation_complete") and not earlier:
            if self.review_record(number).get("claim_comment") != claim.get("id"):
                self.update_review(number, claim_comment=claim.get("id"))
            return None
        # The claim the read showed, else the one recorded when it was posted (a long thread may hide it).
        stored = claim.get("id") if claim is not None else self.review_record(number).get("claim_comment")
        self.update_review(number, withdraw={"id": stored, "why": "lost" if earlier else "unclear"}, pending=None)
        self.state.event("review-claim-lost", pr=number, to=earlier[0] if earlier else None)
        return {**out, **self.withdraw(pr), **({"to": earlier[0]} if earlier else {})}

    def withdraw(self, pr: Mapping[str, object]) -> dict[str, object]:
        """Delete this login's claim comment on ``pr`` (a fresh read) by its own id, and free the slot only once it
        is deleted or a complete read shows it absent; otherwise the withdrawal is kept, retried each round and
        shown on the dashboard."""

        number = int(pr["number"])
        pending = dict(self.review_record(number).get("withdraw") or {})
        cid = pending.get("id") or (self.claim_of(pr) or {}).get("id")
        complete = bool(pr.get("conversation_complete"))
        if cid and (str(cid) in {str(item.get("id")) for item in pr.get("comments") or []} or not complete):  # type: ignore[union-attr]
            try:
                self.github.delete_comment(self.s.repository, str(cid).split(":", 1)[-1])
                gone = True
            except GitHubError as error:
                self.state.event("claim-delete-failed", pr=number, error=str(error)[-300:])
                gone = False
        else:
            gone = complete  # not on a complete read: absent
        if not gone:
            self.update_review(number, withdraw={**pending, "id": cid})
            return {"phase": "review", "pr": number, "outcome": "withdraw-pending"}
        self.update_review(number, closed=str(pending.get("why") or "lost"), withdraw=None)
        return {"phase": "review", "pr": number, "outcome": "claim-lost"}

    def review_due(self, pr: Mapping[str, object], record: Mapping[str, object]) -> tuple[str, str]:
        """``("review", "")`` for a head this login has not reviewed, ``("respond", comment id)`` when the author
        has written since its last review or reply, else ``("", "")``."""

        if record.get("withheld_head") == pr.get("head"):
            return "", ""  # its text was refused: the operator looks at it
        if record.get("reviewed_head") != pr.get("head"):
            return "review", ""
        seen = set(record.get("seen") or [])  # type: ignore[arg-type]
        new = [comment for comment in author_comments(pr) if comment not in seen]
        return ("respond", new[-1]) if new else ("", "")

    def review_claimed(self, number: int) -> dict[str, object] | None:
        """Review a new head of a pull request this worker slot claimed, or answer its author; ``None`` when
        nothing is due or the head may not be reviewed yet."""

        record = self.review_record(number)
        pr = self.github.pull_request(self.s.repository, number)
        if pr.get("state") != "OPEN":
            if not self.s.dry_run:
                self.update_review(number, closed=str(pr.get("state") or "closed").lower())
            return None
        if record.get("withdraw") and not self.s.dry_run:
            return self.withdraw(pr)
        if not self.s.dry_run:
            lost = self.settle_claim(pr)
            if lost is not None:
                return lost
            pending = record.get("pending")
            if isinstance(pending, dict):
                return self.post_pending(number, pending)
        lasting = lasting_problem(pr, base=self.s.base_branch, max_lines=self.profile.review_max_lines)
        if lasting:
            return self.release_review(pr, lasting)  # it will not become reviewable: the slot is freed
        mode, to = self.review_due(pr, record)
        if not mode or self.review_problem(pr, claimed=True):
            return None  # a draft, pending checks or a queue entry passes
        return self.review_head(pr, record, mode=mode, to=to)

    def change_problem(self, pr: Mapping[str, object]) -> str:
        """Why this login may not review the change at this head, from its commits and files, or ``""``: a commit
        this login authored, co-authored or committed, a commit trailer or a path the profile leaves to people,
        or data GitHub gives only in part. Read before any claim, and again for each head reviewed."""

        number, head = int(pr["number"]), str(pr["head"])
        committers = self.github.commit_logins(self.s.repository, number, head)
        if committers is None:
            return "its commits cannot be read in full at this head"
        if self.s.login.lower() in committers:
            return "this account now has commits on it"
        trailers = sorted(key for key in self.profile.review_skip_trailers if f"trailer:{key.lower()}" in committers)
        if trailers:
            return f"its commits carry a {trailers[0]} trailer, which the profile leaves to people"
        paths = self.github.pull_request_files(self.s.repository, number, pr.get("changed_files"))  # type: ignore[arg-type]
        if paths is None:
            return "its changed files cannot be read in full"
        blocked = reserved(paths, self.profile.review_skip_paths)
        if blocked:
            return f"it changes {blocked}, which the profile leaves to people"
        self._paths = paths
        return ""

    def review_head(self, pr: Mapping[str, object], record: Mapping[str, object], *, mode: str,
                    to: str) -> dict[str, object] | None:
        """Have a review agent with no local tools review the head, then post its review or reply."""

        number, head = int(pr["number"]), str(pr["head"])
        out: dict[str, object] = {"phase": "review", "pr": number, "head": head, "mode": mode}
        problem, material = self.change_problem(pr), None
        if not problem:
            paths = self._paths
            material = self.material(pr, paths)
            if material == "moved":
                return {**out, "outcome": "moved", "detail": "its head ref is not at the head GitHub reported"}
            problem = "" if isinstance(material, tuple) else str(material)
        if problem:
            if record.get("claimed_at"):
                return self.release_review(pr, problem)
            self.skip_review(pr, problem)
            return None
        assert isinstance(material, tuple)
        base_tip, merge_base, diff, files = material
        prompt = self.review_prompt(pr, record, merge_base=merge_base, mode=mode, to=to, diff=diff, files=files)
        cwd = Path(tempfile.mkdtemp(prefix="review-", dir=self.prepare_agent_dir()))
        transcript = self.transcripts / f"{time.strftime('%Y%m%d-%H%M%S')}-review-{number}.jsonl"
        try:
            usage = self.run_agent(self.s.agent, prompt, label=f"review-{number}", cwd=cwd, transcript=transcript,
                                   timeout=self.s.fix_timeout, budget_usd=self.s.attempt_budget, restricted=True)
        finally:
            shutil.rmtree(cwd, ignore_errors=True)
        out["usage"] = usage.as_dict()
        if usage.rate_limited:
            self.back_off()
            return {**out, "outcome": "rate-limited"}
        if not confined(usage):
            return {**out, "outcome": "review-failed",
                    "notes": "the run did not finish, or did not report web search and fetch as its only tools"}
        report = parse_report(usage.final_text)
        verdict = " ".join(str(report.get("verdict") or "").lower().replace("_", " ").split())
        if report.get("action") == "reply" and mode == "respond" and str(report.get("reply") or "").strip():
            kind, event = "reply", ""
            body = reply_body(str(report["reply"]), login=self.s.login, agent="Claude Code", head=head, site=self.site,
                              to=to)
        elif report.get("action") == "review" and verdict in VERDICTS and str(report.get("review") or "").strip():
            owner = self.code_owner(paths, base_tip)
            kind, event = "review", "COMMENT" if owner else VERDICTS[verdict]
            body = review_body(str(report["review"]), verdict=verdict, login=self.s.login, agent="Claude Code",
                               guide=", ".join(self.profile.review_guide), base=self.s.base_branch, head=head,
                               site=self.site, to=to, code_owner=owner)
        else:
            return {**out, "outcome": "review-failed", "notes": "the agent gave no usable review or reply"}
        ok, detail = self.publish_ok(base=head, head=head, metadata={"body": body}, public=(head,))
        if not ok:
            self.state.event("review-withheld", pr=number, head=head, detail=detail[-1000:])
            return {**out, "outcome": "review-failed", "notes": "the text did not pass the publication check"}
        if self.s.dry_run:
            (self.state.worker_dir() / f"dry-run-review-{number}.md").write_text(f"{event or kind}\n\n{body}",
                                                                                 encoding="utf-8")
            return {**out, "outcome": "dry-run-review", "verdict": verdict, "posted_as": event or kind}
        pending = {"kind": kind, "head": head, "to": to, "body": body, "event": event, "verdict": verdict,
                   "seen": author_comments(pr)}
        self.update_review(number, pending=pending)
        return {**out, **self.post_pending(number, pending)}

    def post_pending(self, number: int, pending: Mapping[str, object]) -> dict[str, object]:
        """Post a written review or reply once: after the commits at the head reviewed are read again (no commit
        of this login's), one last full read must show this slot's claim standing, the pull request open, ready,
        out of the merge queue, on the same base, at that head, with its required checks passed, and, as a
        complete read, not showing the text posted already."""

        head = str(pending.get("head"))
        out: dict[str, object] = {"phase": "review", "pr": number, "head": head}
        committers = self.github.commit_logins(self.s.repository, number, head)
        pr = self.github.pull_request(self.s.repository, number)
        lost = self.settle_claim(pr)
        if lost is not None:
            return lost
        problem = ("the head moved" if pr.get("head") != head else "it is in the merge queue"
                   if pr.get("in_merge_queue") else self.review_problem(pr, claimed=True))
        if not problem and (committers is None or self.s.login.lower() in committers):
            problem = "its commits changed"
        if problem:
            self.update_review(number, pending=None)
            return {**out, "outcome": "moved", "detail": problem}
        review = pending.get("kind") == "review"
        mark = {"review": pending.get("verdict") if review else "reply", "head": head, "site": self.site,
                "to": pending.get("to")}
        items = pr.get("reviews") if review else [item for item in pr.get("comments") or []  # type: ignore[union-attr]
                                                  if item.get("kind") == "comment"]
        try:
            if not any(str(item.get("author") or "").lower() == self.s.login.lower()
                       and parse_marker(item.get("body")) == mark for item in items or []):  # type: ignore[union-attr]
                if review:
                    self.github.post_review(self.s.repository, number, commit=head, body=str(pending["body"]),
                                            event=str(pending["event"]))
                else:
                    self.github.comment(self.s.repository, number, str(pending["body"]))
        except SecretError:
            # The same text would be refused every round: it waits for the operator, and the head is not reviewed.
            self.update_review(number, pending=None, withheld_head=head)
            self.state.event("review-withheld", pr=number, head=head, reason="it looks like it holds a secret")
            return {**out, "outcome": "withheld"}
        self.update_review(number, pending=None, seen=pending.get("seen"), last_action_at=utc_now(),
                           **({"reviewed_head": head, "verdict": pending.get("verdict")} if review else {}))
        self.state.event("reviewed" if review else "replied", pr=number, head=head, verdict=pending.get("verdict"),
                         posted_as=pending.get("event") or "reply")
        return {**out, "outcome": "reviewed" if review else "replied", "verdict": pending.get("verdict"),
                "posted_as": pending.get("event") or "reply"}

    def release_review(self, pr: Mapping[str, object], reason: str) -> dict[str, object] | None:
        """Stop reviewing a pull request this slot claimed, saying why once (``reason`` is one of the loop's fixed
        sentences); the slot is then free. A pull request a worker released is left to people."""

        number = int(pr["number"])
        if self.s.dry_run:
            return None
        # A fresh read right before the comment: still open, at the head the reason is about, and this slot's claim.
        fresh = self.github.pull_request(self.s.repository, number)
        if fresh.get("state") != "OPEN":
            self.update_review(number, closed=str(fresh.get("state") or "closed").lower())
            return None
        if fresh.get("head") != pr.get("head") or self.review_record(number).get("worker") != self.s.worker_id:
            return None  # the next round decides on the new state
        if self.claim_of(fresh) is None:
            if fresh.get("conversation_complete"):
                self.update_review(number, closed="withdrawn")  # someone removed the claim: nothing to release
            return None
        if not self.posted(fresh, review="released", site=self.site):
            self.github.comment(self.s.repository, number, f"This worker releases its claim on this review: {reason}."
                                "\n\n" + marker({"review": "released", "site": self.site}))
        self.update_review(number, stopped=utc_now(), stopped_why=reason, pending=None)
        self.state.event("review-released", pr=number, reason=reason)
        return {"phase": "review", "pr": number, "outcome": "released", "reason": reason}

    def material(self, pr: Mapping[str, object], paths: Sequence[str]) -> tuple[str, str, str, list[str]] | str:
        """The base tip, the merge base, the diff against it and the changed files' contents at the head, fetched
        as objects only (nothing of the pull request is checked out or run); ``"moved"`` when the head ref is not
        at the head read, else why not, as a verdict needs every changed file: one present at the head that
        cannot be read as text, or more than a review prompt holds."""

        number, head = int(pr["number"]), str(pr["head"])
        with self.state.lock("git"):
            if gitops.fetch_pull_head(self.s.checkout, self.s.repository, number, env=self.env) != head:
                return "moved"
        base_tip = self.fetch_base()
        merge_base = gitops.merge_base(self.s.checkout, head, base_tip)
        diff = gitops.git(self.s.checkout, "-c", "color.ui=false", "-c", "diff.external=", "-c", "core.quotePath=false",
                          "diff", "--no-ext-diff", "--no-textconv", "-M", merge_base, head).stdout
        files, size = [], 0
        for path in paths:
            if not gitops.git(self.s.checkout, "ls-tree", "-z", head, "--", path).stdout:
                continue  # deleted at the head, or the old name of a renamed file
            try:
                text = gitops.read_blob(self.s.checkout, head, path)
            except GitError:
                text = "\0"
            if "\0" in text:
                return f"{path} cannot be read as text at its head"
            size += len(text)
            files.append(f"#### `{path}`\n\n```\n{text}\n```")
        if len(diff) > _MAX_DIFF or size > _MAX_FILES:
            return "it is longer than a review prompt holds in full"
        return base_tip, merge_base, diff, files

    def review_prompt(self, pr: Mapping[str, object], record: Mapping[str, object], *, merge_base: str, mode: str,
                      to: str, diff: str, files: Sequence[str]) -> str:
        """The whole review as one prompt: the base branch's rules, then the pull request as data."""

        head = str(pr["head"])
        boundary = f"======== DATA {secrets.token_hex(8)} ========"
        sections: list[str] = []
        with self.state.lock("base-checkout"):
            root = self.base_checkout()
            for name in self.profile.review_guide:
                path = (root / name).resolve()
                text = path.read_text(encoding="utf-8", errors="replace")[:150_000] \
                    if path.is_relative_to(root.resolve()) and path.is_file() else "(missing on the base branch)"
                sections.append(f"### `{name}`\n\n{text}")
            for name in ("lean-toolchain", "lake-manifest.json"):
                if (root / name).is_file():
                    sections.append(f"### `{name}` (the pins)\n\n```\n{(root / name).read_text(encoding='utf-8')[:20000]}\n```")
        lines = [f"# #{pr['number']}: {pr.get('title')}", f"Author: @{pr.get('author')}", f"Branch: {pr.get('branch')}",
                 "", str(pr.get("body") or "")]
        for review in pr.get("reviews") or []:  # type: ignore[union-attr]
            lines += ["", f"## Review by @{review.get('author')} ({review.get('state')}) at {review.get('submitted_at')}"
                      f" of {review.get('commit')}", "", str(review.get("body") or "")]
        for comment in pr.get("comments") or []:  # type: ignore[union-attr]
            if comment.get("kind") != "review":
                where = f" on `{comment.get('path')}` line {comment.get('line')}" if comment.get("path") else ""
                lines += ["", f"## {comment.get('kind')} {comment.get('id')} by @{comment.get('author')} at "
                          f"{comment.get('created_at')}{where}", "", str(comment.get("body") or "")]
        checks = [f"- {prstate.check_label(key)}: {check.get('conclusion') or check.get('status')}"
                  for key, check in sorted(prstate.latest_checks(pr).items())]
        if mode == "respond":
            task = (f"You reviewed this head before (your verdict: {record.get('verdict')}), and its author has written "
                    f"since, last in comment {to}. Read the thread: post an updated review if what they wrote changes "
                    "your verdict or findings, else reply to them.")
            reply = '`{"action": "reply", "reply": "..."}` to answer the author without a new verdict.'
        else:
            earlier = (f" You reviewed an earlier head (your verdict: {record.get('verdict')}): review this one afresh "
                       "and check that your earlier findings are resolved.") if record.get("reviewed_head") else ""
            task = "Review the pull request's head and give your verdict." + earlier
            reply = "nothing else: this head needs a verdict."
        instructions = self.profile.instructions
        return render("review.md", {
            "repository": self.s.repository, "number": str(pr["number"]), "head": head, "merge_base": merge_base,
            "base_branch": self.s.base_branch, "task": task, "rules": "\n\n".join(sections),
            "instructions": f"\n### The project's instructions for this worker\n\n{instructions}" if instructions else "",
            "checks": "\n".join(checks) or "(none reported)", "boundary": boundary, "pr": "\n".join(lines),
            "diff": diff, "files": "\n\n".join(files) or "(none)", "reply_option": reply,
        })

    def code_owner(self, paths: Sequence[str], base_tip: str) -> bool:
        """Whether the base branch's CODEOWNERS names this account, directly or through a team it belongs to (or
        whose membership cannot be read), as an owner of one of ``paths``."""

        text = ""
        for name in CODEOWNERS_PATHS:
            try:
                text = gitops.read_blob(self.s.checkout, base_tip, name)
                break
            except GitError:
                continue
        rules = parse_codeowners(text)
        login = self.s.login.lower()
        for owners in {owners_of(path, rules) for path in paths}:
            for owner in owners:
                name = owner.lstrip("@").lower()
                if name == login:
                    return True
                if "/" in name:
                    if name not in self._teams:
                        org, team = name.split("/", 1)
                        self._teams[name] = self.github.team_member(org, team, self.s.login)
                    if self._teams[name] is not False:
                        return True
        return False

    # ---------------------------------------------------------------- agents

    def common_values(self) -> dict[str, str]:
        rules = [name for name in _RULE_FILES if (self.worktree / name).is_file()]
        return {
            "repository": self.s.repository,
            "worktree": str(self.worktree),
            "rules_files": ", ".join(f"`{name}`" for name in rules) or "the repository's README",
            "instructions": self.profile.instructions,
            "report_path": str(self.report_path),
        }

    @property
    def report_path(self) -> Path:
        """Where the agent writes its report: in its own directory, which is recreated for every run."""

        return self.agent_dir / "report.json"

    @property
    def transcripts(self) -> Path:
        """Where the loop keeps transcripts, prompts and standard error: its own, bound into no sandbox."""

        return self.scratch / "transcripts"

    def agent_round(self, prompt_name: str, values: Mapping[str, str], *, label: str,
                    timeout: float | None = None, cwd: Path | None = None) -> tuple[Usage, dict[str, object]]:
        workspace.remove(self.report_path)
        merged = {**self.common_values(), **values}
        prompt = render("common.md", merged) + "\n" + render(prompt_name, merged)
        stamp = time.strftime("%Y%m%d-%H%M%S")
        transcript = self.transcripts / f"{stamp}-{label}.jsonl"
        usage = self.run_agent(self.s.agent, prompt, label=label, cwd=cwd or self.worktree, transcript=transcript,
                               timeout=timeout or self.s.fix_timeout, budget_usd=self.s.attempt_budget)
        report = read_report(self.report_path)
        workspace.remove(self.report_path)
        return usage, report

    def account(self, usage: Usage, label: str, cap: float | None = None) -> None:
        """Record an agent run's cost. A run that ended without saying what it cost counts as --attempt-budget,
        its cap; with no cap, a budgeted loop stops rather than count it as free."""

        estimated = False
        if usage.cost_usd is None and self.s.budget is not None:
            # Only Claude Code enforces --attempt-budget (as --max-budget-usd), so only its runs have a known cap.
            if cap is not None and usage.backend == "claude":
                usage.cost_usd, estimated = cap, True
            else:
                reason = f"the cost of agent run {label} is unknown, so the budget cannot be kept"
                # For the whole run: no peer, and no restart, may spend past it.
                (self.state.root / f"budget-stop-{self.s.run_id}").write_text(reason + "\n", encoding="utf-8")
                self.request_stop(reason)
        self.state.event("agent", label=label, cost_estimated=estimated, **usage.as_dict())

    def run_agent(self, spec: AgentSpec, prompt: str, *, label: str, **options: object) -> Usage:
        """Run an agent and account for its cost, a stopped run's included. Nothing is dispatched once the
        worker should stop (a budget spent, a run-wide stop, a STOP file). The repository's own settings are
        read before and after: a run that changed one has it put back, and the round ends there."""

        reason = self.should_stop()
        if reason:
            self.request_stop(reason)
            raise Stopped(None)
        cap = options.get("budget_usd")
        cap = float(cap) if isinstance(cap, (int, float)) else None
        settings = gitops.settings_snapshot(self.worktree if (self.worktree / ".git").exists() else self.s.checkout)
        try:
            usage = self.runner.run(spec, prompt, **options)  # type: ignore[arg-type]
        except Stopped as stop:
            if stop.usage is not None:
                self.account(stop.usage, label, cap)
            self.reap()  # before the settings are read back, as on the path that finishes
            self.settings_back(settings, label, raising=False)
            raise
        self.reap()  # before the report, the settings and the tree are read again
        self.account(usage, label, cap)
        self.settings_back(settings, label)
        return usage

    def verify_change(self, base: str, targets: dict[str, dict[str, object]] | None, phase: str | None):
        """Run the harness's checks on the worktree, from a directory of the loop's own making.

        The checks' directory is made again first, so nothing an earlier run left in it — a home replaced
        by a link into the operator's own, above all — is there for this one, and everything the run
        leaves behind is stopped afterwards, before the loop reads or writes what that run could reach.
        """

        self.prepare_checks_dir()
        try:
            return verify.run_steps(self.worktree, base=base, profile=self.profile, env=self.check_env,
                                    targets=targets, phase=phase, box=self.box, repair=self.s.checkout,
                                    reap=self.reap)
        finally:
            self.reap()

    def prepare_checks_dir(self) -> Path:
        """The checks' directory, made again, with the environment and the sandbox that name it."""

        made = workspace.fresh_directory(self.checks_dir)
        self.refresh_env()
        return made

    def prepare_lake(self) -> list[str]:
        """Give the worktree its Lake packages, copying them inside the checks' own sandbox.

        The copy writes into the worktree, which a check may write too, so it runs with the same
        confinement: a link in its way can only name something that sandbox could already reach.
        """

        box = sandbox.choose(kind="" if self.s.unconfined_checks else None, home=self.checks_dir,
                             writable=[self.worktree, self.checks_dir],
                             readable=[self.s.checkout / ".lake"])
        return gitops.prepare_lake(self.worktree, self.s.checkout, box)

    def reap(self) -> None:
        """Stop everything a sandboxed run left behind, before the loop touches what it could write."""

        stopped = sandbox.reap_orphans()
        if stopped:
            self.state.event("run-left-processes", pids=stopped[:20], subreaper=self.subreaper)

    def agent_workspace(self, prefix: str) -> Path:
        """An empty directory under the agent's own, for a run that must not work in the worktree.

        The triage and pull-request-text runs judge text, not code, so they are given a directory of
        their own rather than the worktree. It has to be one the agent's sandbox can reach: the loop's
        own directory is hidden there, and a run with its working directory missing cannot start.
        """

        return Path(tempfile.mkdtemp(prefix=prefix, dir=self.prepare_agent_dir()))

    def prepare_agent_dir(self) -> Path:
        """Make the agent's directory again, so nothing an earlier run left in it is there for this one.

        It is the only place besides the worktree that an agent may write, so a run that replaced it, or
        one of the files in it, with a link into the operator's home would otherwise send the next run's
        prompt, report or configuration there. The loop does this while no run of its own is going, and
        stops whatever an earlier run left behind first, so nothing can put a link back once it is made.
        """

        self.reap()
        return workspace.fresh_directory(self.agent_dir)

    def settings_back(self, before: Mapping[str, bytes | None], label: str, *, raising: bool = True) -> None:
        """Put back any of the repository's settings the run changed; with ``raising``, end the round there.

        A changed ``config``, ``info/attributes`` or ``config.worktree`` can make a later Git call of the
        loop's, which carries the operator's credentials, run a program or reach another host.
        """

        moved = gitops.restore_settings(before, self.s.checkout)
        if not moved:
            return
        self.state.event("git-settings-restored", label=label, files=moved[:20])
        if raising:
            raise WorkerError(f"the run {label} changed the repository's Git settings, which have been put "
                              f"back: {', '.join(moved[:5])}")

    # ---------------------------------------------------------------- authoring

    def ensure_worktree(self, start: str) -> bool:
        with self.state.lock("git"):
            gitops.ensure_worktree(self.s.checkout, self.worktree, start)
        flag = self.state.worker_dir() / "worktree-read-only"
        if flag.exists():
            # A review that stopped before it made the checkout writable again.
            gitops.set_writable(self.worktree, True)
            flag.unlink(missing_ok=True)
        self.refresh_env()
        return True

    def refresh_env(self) -> None:
        """Clean the environment of agents and checks against the configuration Git reads where they run: the
        checkout's and, once it exists, the worker worktree's own."""

        places = [self.s.checkout, *([self.worktree] if (self.worktree / ".git").exists() else [])]
        self.check_env = check_env(self.agent_env, scratch=self.scratch, checkout=places,
                                   home_root=self.checks_dir)
        self.box = self.checks_sandbox()
        if hasattr(self.runner, "env"):
            self.runner.env = agent_env(self.agent_env, scratch=self.scratch, checkout=places)
        if hasattr(self.runner, "box"):
            self.runner.box = self.agent_sandbox()

    def checks_sandbox(self) -> sandbox.Sandbox:
        """How the build, the statement probe and the profile's commands are confined: they see their own
        home, the worktree and Lean's toolchain store (read-only), and no network.

        The checkout's Git directory is read-only too, so a check can read the repository but cannot leave a
        hook, a filter or a remote behind; the worktree's own Git directory stays writable, since Git writes
        its index there to answer the simplest question about the tree.
        """

        readable, writable = [], [self.worktree]
        elan = self.check_env.get("ELAN_HOME")
        readable += sandbox.toolchain_paths(Path(elan) if elan else None)
        readable += gitops.git_directories(self.s.checkout)
        # The worktree's own Git directory is read-only as well, so no file of the repository's settings
        # is left where a check could write one: a check that needs an index writes it in its own home.
        own = gitops.git(self.worktree, "rev-parse", "--absolute-git-dir", check=False) \
            if (self.worktree / ".git").exists() else None
        if own is not None and own.returncode == 0 and own.stdout.strip():
            readable.append(Path(own.stdout.strip()))
        return sandbox.choose(kind="" if self.s.unconfined_checks else None,
                              home=Path(self.check_env["HOME"]), writable=[*writable, self.checks_dir],
                              readable=readable, hide=[self.state.root])

    def agent_sandbox(self) -> sandbox.Sandbox:
        """How a coding agent is confined: its own home and configuration, the worktree, the directory it
        writes its report in, the programs it runs read-only, and the network, which its model is on.

        What it must still find under the operator's home is bound back read-only: its own install, the
        interpreter the loop runs under, this engine, and Lean's toolchain.
        Everything else of that home — ``~/.config/gh``, ``~/.git-credentials``, ``~/.ssh``, another
        backend's login — is behind an empty filesystem, as are the temporary and runtime directories where
        an agent socket would be, and the rest of the state directory, where the loop keeps what it knows
        about its own pull requests.
        """

        home = Path(os.path.expanduser("~"))
        # The interpreter this loop runs under, as it is and as it resolves: a virtual environment, a tool
        # install (uv, pipx) or a symbolic link on PATH, each of which can live under the operator's home.
        readable = [self.s.plugin_root, Path(sys.prefix), Path(sys.exec_prefix), Path(sys.base_prefix),
                    # pip --user puts the modules here and the programs beside them, not in ~/.local itself.
                    Path(sysconfig.get_path("purelib", "posix_user")), Path(sys.executable).parent,
                    Path(sys.executable).resolve().parent,
                    *sandbox.toolchain_paths(Path(self.check_env["ELAN_HOME"]) if self.check_env.get("ELAN_HOME")
                                             else None),
                    *gitops.git_directories(self.s.checkout)]
        for name in ("claude", "codex", "node", "autoform", "gh"):
            found = lean_probe.find_program(name)
            if found:
                # Where it sits and, only where that is what it is, its install root (sandbox.install_root).
                readable += sandbox.install_root(Path(found))
        for name in (".local/share/claude", ".claude/local", ".local/share/codex", ".nvm", ".volta", ".bun"):
            if (home / name).exists():
                readable.append(home / name)
        readable = [path for path in dict.fromkeys(readable) if path != home and path not in (Path("/"), Path("/usr"))]
        return sandbox.choose(kind="" if self.s.unconfined_agent else None, home=self.agent_dir,
                              writable=[self.worktree, self.agent_dir, *self.s.agent_paths],
                              readable=readable, hide=[self.state.root], network=True)

    def task_list(self, max_age: float = TASKS_SECONDS) -> TaskList:
        def fetch() -> dict[str, object]:
            # The picker is the project's code: it runs from the base branch's tip, never a changed copy.
            with self.state.lock("base-checkout"):
                tasks = load_tasks(self.profile, self.base_checkout(), tasks_override=self.s.tasks_override,
                                   env=self.project_env(token=True),
                                   open_pulls=lambda: self.github.open_pull_request_texts(self.s.repository))
            free, taken, issues = list(tasks.free), tasks.taken, {}
            if self.profile.claim_issues:
                found = self.github.claim_issue_texts(self.s.repository, self.profile.claim_issues)
                opened = {issue["number"]: str(issue.get("created_at") or "") for issue in found}
                issues = {task: sorted(opened.get(number, "") for number in numbers)
                          for task, numbers in self.taken_by(found, tasks.items or tasks.free).items()}
                taken += len([task for task in free if task_id(task) in issues])
                free = [task for task in free if task_id(task) not in issues]
            return {"items": list(tasks.items), "free": free, "source": tasks.source, "commit": tasks.commit,
                    "taken": taken, "claims": tasks.claims, "issues": issues}

        data = self.cached("tasks", max_age, fetch)
        self._issue_claims = dict(data.get("issues") or {})
        return TaskList(items=tuple(data["items"]), free=tuple(data["free"]), source=str(data["source"]),
                        commit=data.get("commit"), taken=int(data.get("taken") or 0), claims=data.get("claims"))

    def still_ours(self, task: Mapping[str, object], number: int, created_at: object) -> tuple[str, str]:
        """Whether the draft pull request ``number``, which GitHub says was created at ``created_at``, may still
        hand ``task`` in, by one fresh run of the project's picker: ``("ours", "")`` when no pull request (merged
        ones included) or claim issue opened before the draft takes the task (the first claim stands, so a younger
        claimant does not count; GitHub numbers pull requests in the order they are opened), ``("older", why)``
        on positive evidence that an older one does, and ``("unknown", why)`` otherwise: the picker fails or does
        not say, the task is no longer listed, or a creation time is missing."""

        try:
            tasks = self.task_list(max_age=0)
        except (TaskError, GitHubError, GitError) as error:
            return "unknown", f"the task picker failed: {str(error)[-200:]}"
        tid = task_id(task)
        if tasks.claims is None:
            return "unknown", "the task picker did not say which pull requests take each task"
        if tid not in {task_id(item) for item in tasks.items}:
            return "unknown", "the task is no longer listed"
        if tid not in tasks.claims and tid not in {task_id(item) for item in tasks.free} \
                and tid not in self._issue_claims:
            return "unknown", "the task picker neither lists the task as free nor says what takes it"
        older = sorted(int(other) for other in tasks.claims.get(tid, []) if int(other) < number)
        if older:
            return "older", f"#{older[0]} is older"
        issues = self._issue_claims.get(tid, [])
        if issues and (not created_at or not all(issues)):
            return "unknown", "a creation time is missing"
        if any(created < str(created_at) for created in issues):
            return "older", "an older claim issue takes it"
        return "ours", ""

    def origin(self) -> dict[str, str]:
        """Who made a pending publication or a release obligation: only a worker of the same origin acts on it."""

        return {"login": self.s.login.lower(), "repository": self.s.repository.lower(),
                "push_repository": self.s.push_repository.lower(), "claims_repo": str(self.s.claims_repo)}

    def mine(self, record: Mapping[str, object]) -> bool:
        return all(str(record.get(key) or "") == value for key, value in self.origin().items())

    def pending_records(self, *, everyone: bool = False) -> list[dict[str, object]]:
        """Branches this origin pushed whose pull request is not known to be open yet (see recover_pending);
        with ``everyone``, every origin's (they all hold a task and a slot)."""

        records = [self.state.read_json(path, {}) for path in sorted((self.state.root / "pending").glob("*.json"))]
        return [record for record in records if isinstance(record, dict) and record.get("branch")
                and (everyone or self.mine(record))]

    def capacity_used(self, prs: Sequence[Mapping[str, object]]) -> int:
        """Open pull requests (on GitHub, or opened here and not seen closed), pushed branches waiting for theirs,
        and other workers' attempts under way: what --max-open-prs bounds."""

        numbers = {int(pr["number"]) for pr in prs}
        for path in (self.state.root / "prs").glob("*.json"):
            record = self.state.read_json(path, {})
            if (isinstance(record, dict) and isinstance(record.get("number"), int) and not record.get("closed")
                    and str(record.get("push_repository") or "").lower() == self.s.push_repository.lower()):
                numbers.add(int(record["number"]))
        # An attempt whose draft pull request is open is counted once, as that pull request.
        attempts = [stem for stem in self.attempts_in_flight()
                    if (self.state.read_json(self.state.root / "attempts" / f"{stem}.json", {}) or {}).get("pr")
                    not in numbers]
        return len(numbers) + len(self.pending_records()) + len(attempts)

    def attempts_in_flight(self) -> list[str]:
        """Workers of this state directory with an author attempt under way (their process still runs)."""

        live = []
        for path in (self.state.root / "attempts").glob("*.json"):
            data = self.state.read_json(path, {})
            pid = data.get("pid") if isinstance(data, dict) else None
            try:
                if isinstance(pid, int) and pid != os.getpid():
                    os.kill(pid, 0)
                    live.append(path.stem)
            except ProcessLookupError:
                path.unlink(missing_ok=True)
            except PermissionError:
                live.append(path.stem)
        return live

    def author(self, prs: Sequence[Mapping[str, object]] = ()) -> dict[str, object]:
        tasks = self.task_list()
        own = {str(parse_marker(str(pr.get("body") or "")).get("task")) for pr in prs}
        scores = self.triage_scores()
        low = {task for task, score in scores.items() if score < self.s.min_score} if self.s.triage else set()
        pending = {str(data.get("task")) for data in self.pending_records(everyone=True)}
        skip = self.state.failed_recently() | self.claimed_by_others() | own | low | pending
        picks = candidates(tasks.free, phases=self.s.phases, skip=skip, only=self.s.only_task, rng=self.rng)
        if self.s.triage and not self.s.only_task:
            # Free tasks already rated feasible (one a stopped attempt released, say) come before new picks.
            rated = [task for task in candidates(tasks.free, phases=self.s.phases, skip=skip, rng=self.rng, limit=None)
                     if scores.get(task_id(task), 0) >= self.s.min_score]
            known = {task_id(task) for task in rated}
            picks = rated + [task for task in picks if task_id(task) not in known]
        if picks and self.s.triage and not self.s.only_task:
            picks = self.feasible(picks, scores)
            if not picks:
                return {"phase": "idle", "outcome": "no-feasible-task", "scored": len(scores)}
        if not picks:
            if self.s.only_task:
                return {"phase": "idle", "outcome": "done", "reason": f"task {self.s.only_task} is not free"}
            return {"phase": "idle", "outcome": "no-free-task", "free": len(tasks.free)}
        marker_file = self.state.root / "attempts" / f"{self.s.worker_id}.json"
        with self.state.lock("author-start"):
            # Under the lock, so that workers sharing --max-attempts or --max-open-prs cannot both take the last
            # attempt or the last open pull request.
            if self.s.max_attempts is not None and self.state.attempts(run=self.s.run_id) >= self.s.max_attempts:
                return {"phase": "idle", "outcome": "following", "reason": "the last attempt was taken"}
            # A fresh read: another worker may have opened a pull request since this round began.
            if self.capacity_used(self.loop_pull_requests(max_age=0)) >= self.s.max_open_prs:
                return {"phase": "idle", "outcome": "backpressure", "open": len(prs)}
            for task in picks:
                target = claim_target(task)
                # A dry run claims nothing: it only checks the claim is free.
                if self.s.dry_run or self.board.acquire(author_claim_key(target), note=self.claim_note(task),
                                                        target=target):
                    break
            else:
                return {"phase": "idle", "outcome": "claims-taken", "tried": len(picks)}
            self.state.write_json(marker_file, {"pid": os.getpid(), "task": task_id(task), "at": utc_now()})
            self.state.event("author-start", task=task_id(task), title=task.get("title"), agent=self.s.agent.label)
        self._pushed = False
        self._draft = None
        try:
            return self.attempt(task, target)
        except BaseException:
            # A pushed branch keeps its claim: the next round opens its pull request (recover_pending).
            if not self._pushed:
                self.release(target, "the attempt stopped")
            raise
        finally:
            # A draft left open (an error, a rate limit) is the next round's to hand in or close (tend_drafts).
            self._draft = None
            marker_file.unlink(missing_ok=True)

    def triage_scores(self) -> dict[str, int]:
        """The triage agent's scores so far, by task id, from every worker of this state directory."""

        scores: dict[str, int] = {}
        for row in self.state.lines(self.state.root / "triage.jsonl"):
            if isinstance(row.get("score"), int) and isinstance(row.get("task"), str):
                scores[row["task"]] = int(row["score"])
        return scores

    def feasible(self, picks: Sequence[dict[str, object]], scores: Mapping[str, int]) -> list[dict[str, object]]:
        """The picks the triage agent rates at least ``--min-score``, rating at most a few new ones per round."""

        assert self.s.triage is not None
        base_tip = self.fetch_base()
        self.ensure_worktree(base_tip)
        gitops.reset_worktree(self.worktree, base_tip)
        chosen: list[dict[str, object]] = []
        rated = 0
        for task in picks:
            score = scores.get(task_id(task))
            if score is None:
                if rated >= TRIAGE_PER_ROUND:
                    break
                rated += 1
                score = self.rate(task)
            if score is not None and score >= self.s.min_score:
                chosen.append(task)
                break
        return chosen

    def rate(self, task: Mapping[str, object]) -> int | None:
        assert self.s.triage is not None
        values = {
            "minutes": str(int(self.s.attempt_timeout // 60)),
            "title": str(task.get("title") or ""),
            "article_path": str(task.get("article_path") or ""),
            "statement": verify.statement_text(self.worktree, declarations(task)) or "(no statement found)",
        }
        transcript = self.transcripts / f"{time.strftime('%Y%m%d-%H%M%S')}-triage.jsonl"
        usage = self.run_agent(self.s.triage, render("triage.md", values), label=f"triage-{task_id(task)[:15]}",
                               cwd=self.agent_workspace("triage-"), transcript=transcript, timeout=900)
        match = re.search(r"\{[^{}]*\}", usage.final_text)
        score: int | None = None
        reason = ""
        if match:
            try:
                verdict = json.loads(match.group(0))
                value = verdict.get("score")
                score = value if isinstance(value, int) and 1 <= value <= 5 else None
                reason = str(verdict.get("reason") or "")
            except ValueError:
                pass
        if usage.rate_limited:
            self.back_off()
            return None
        self.state.append(self.state.root / "triage.jsonl", {"at": utc_now(), "task": task_id(task), "score": score,
                                                              "reason": reason[:300], "worker": self.s.worker_id})
        return score

    def abandon(self, task: Mapping[str, object], target: str, outcome: str, notes: str = "",
                record: bool = True) -> dict[str, object]:
        self.close_draft(DRAFT_REASONS.get(outcome, DRAFT_CLOSED))
        self.release(target, outcome)
        # A dry run's outcomes stay out of the state a real run reads.
        if record and not self.s.dry_run:
            self.state.record_failure(task_id(task), outcome, notes)
        return {"phase": "author", "task": task_id(task), "outcome": outcome, "notes": notes[-2000:]}

    def base_facts(self, task: Mapping[str, object], commit: str) -> dict[str, dict[str, object]] | str:
        """The base's statement facts of a proof task's declarations, or why there are none."""

        names = declarations(task)
        cache = self.state.root / "facts" / f"{task_id(task)}-{commit[:16]}.json"
        cached = self.state.read_json(cache)
        if isinstance(cached, dict) and set(cached) == set(names):
            return cached
        modules = verify.locate_modules(self.worktree, names)
        missing = [name for name, module in modules.items() if module is None]
        if missing:
            return f"the base's sources declare no buildable {', '.join(missing)}"
        wanted = sorted({module for module in modules.values() if module})
        self.prepare_checks_dir()
        built = gitops.run_command(verify.confine(self.box, ["lake", "build", *wanted], cwd=self.worktree),
                                   cwd=self.worktree, env=self.check_env, timeout=7200)
        self.reap()
        if built.returncode != 0:
            return "the base does not build: " + (built.stdout + built.stderr)[-1500:]
        facts = verify.statement_facts(self.worktree, wanted, names, env=self.check_env, box=self.box)
        self.reap()
        absent = [name for name in names if not (facts.get(name) or {}).get("found")]
        if absent:
            return f"the statement probe found no {', '.join(absent)} on the base"
        proved = [name for name in names if not facts[name].get("wanted")
                  and not set(facts[name].get("axioms") or []) - verify.STANDARD_AXIOMS]
        if proved and len(proved) == len(names):
            return "the base already proves " + ", ".join(proved)
        self.state.write_json(cache, facts)
        return facts

    def targets_at(self, pr: Mapping[str, object], record: Mapping[str, object],
                   base: str) -> tuple[dict[str, dict[str, object]] | None, str]:
        """The statement facts a repair of a proof pull request is checked against, read on ``base``.

        Returns the facts (``None`` when the fidelity check does not apply) and, when ``base`` no longer has
        the task's wanted declarations, why the pull request needs a person.
        """

        found = parse_marker(str(pr.get("body") or ""))
        phase = str(record.get("phase") or found.get("phase") or "proof")
        names = record.get("declarations") or found.get("declarations") or []
        if not self.profile.statement_fidelity or phase != "proof" or not names:
            return None, ""
        task = {"article_id": record.get("task") or found.get("task"),
                "lean_targets": [{"declaration": name} for name in names]}  # type: ignore[union-attr]
        gitops.reset_worktree(self.worktree, base)
        self.prepare_lake()
        facts = self.base_facts(task, base)
        if isinstance(facts, str):
            return None, f"the base branch changed under it: {facts}"
        return facts, ""

    def attempt(self, task: dict[str, object], target: str) -> dict[str, object]:
        base_tip = self.fetch_base()
        self.ensure_worktree(base_tip)
        gitops.reset_worktree(self.worktree, base_tip)
        if self.profile.pr_claim == "draft" and not self.s.dry_run:
            refused = self.open_draft(task, target, base_tip)
            if refused is not None:
                return refused
        lake = self.prepare_lake()
        phase = str(task.get("phase") or "proof")
        facts: dict[str, dict[str, object]] | None = None
        if phase == "proof" and self.profile.statement_fidelity and declarations(task):
            found = self.base_facts(task, base_tip)
            if isinstance(found, str):
                return self.abandon(task, target, "stale-task", found)
            facts = found
        values = {
            **self.common_values(),
            "task_block": "```json\n" + json.dumps(task, indent=1, sort_keys=True)[:20000] + "\n```",
            "phase": phase,
            "procedure": f"{SOLVE_ISSUE.as_posix()}#{SOLVE_ISSUE_TASK}",
            "base": base_tip,
            "minutes": str(int(self.s.attempt_timeout // 60)),
            "verify_hint": "".join(f"; `{' '.join(command)}`" for command in self.profile.verify_commands) + ".",
            "template_hint": (
                "Fill in the repository's template, `.github/pull_request_template.md`, ticking only what is true."
                if (self.worktree / ".github" / "pull_request_template.md").is_file() else ""
            ),
        }
        usage, report = self.agent_round("author.md", values, label=f"author-{task_id(task)[:15]}",
                                         timeout=self.s.attempt_timeout)
        result: dict[str, object] = {"phase": "author", "task": task_id(task), "usage": usage.as_dict(), "lake": lake}
        if usage.rate_limited:
            self.back_off()
            self.release(target, "rate limited")
            return {**result, "outcome": "rate-limited"}
        status = str(report.get("status") or "failed")
        if status != "done":
            outcome = "blocked" if status == "blocked" else "failed"
            notes = str(report.get("notes") or usage.error or ("timed out" if usage.timed_out else ""))
            return {**result, **self.abandon(task, target, outcome, notes)}
        check = self.verify_change(base_tip, facts, phase)
        rounds = [check.brief()]
        for attempt in range(2):
            if check.ok:
                break
            findings = "\n\n".join(f"### {step['step']}\n```\n{step['detail']}\n```" for step in check.failures())
            fix_usage, fixed = self.agent_round(
                "fix_verify.md", {**values, "findings": findings[-30000:]}, label=f"fixverify-{task_id(task)[:15]}-{attempt}"
            )
            if fix_usage.rate_limited or fixed.get("status") != "done":
                break
            report = {**report, **{key: value for key, value in fixed.items() if value}}
            check = self.verify_change(base_tip, facts, phase)
            rounds.append(check.brief())
        result["verify"] = rounds
        if not check.ok:
            failed = "\n".join(f"{step['step']}: {str(step['detail'])[-500:]}" for step in check.failures())
            return {**result, **self.abandon(task, target, "verify-failed", failed)}
        return {**result, **self.publish(task, target, report, base_tip, check)}

    def claim_branch(self, task: Mapping[str, object]) -> str | None:
        """The task's claim branch: the one its row names (``claim_branch``, as atlas-lean's picker gives it) when
        the profile has claim branches and it is one of them; ``None`` otherwise. A claim of the task comes from
        that branch, exactly, so that a lookup by its name finds the claim."""

        prefix, name = self.profile.claim_branch_prefix, task.get("claim_branch")
        if not prefix or not isinstance(name, str) or not name.startswith(prefix) or name == prefix:
            return None
        return name

    def claim_branch_held(self, task: Mapping[str, object], branch: str) -> bool:
        """Whether ``branch`` is the task's claim branch and the push repository has it already: another claim
        of the task holds it, as no second branch of the name can be made there."""

        return self.claim_branch(task) == branch and gitops.remote_branch(
            gitops.remote_url(self.s.push_repository), branch, gh=self.github.gh, env=self.env) is not None

    def branch_name(self, task: Mapping[str, object]) -> str:
        if (claim := self.claim_branch(task)) is not None:
            return claim
        names = declarations(task)
        stem = names[0].rsplit(".", 1)[-1] if names else str(task.get("title") or "task")
        base = f"{self.s.branch_prefix}{slug(stem)}-{str(task.get('article_id') or task_id(task))[3:9]}"
        url = gitops.remote_url(self.s.push_repository)
        name, n = base, 1
        while gitops.remote_branch(url, name, gh=self.github.gh, env=self.env) is not None:
            n += 1
            name = f"{base}-{n}"
        return name

    def protected(self) -> list[str]:
        """Branches never pushed: the base branch, the push repository's default branch, ``main`` and ``master``."""

        # Read again before every push: the push repository's default branch can change.
        default = str(self.github.repository(self.s.push_repository).get("default_branch") or "")
        return sorted({self.s.base_branch, "main", "master", *([default] if default else [])})

    def publish(self, task: dict[str, object], target: str, report: Mapping[str, object], base_tip: str,
                check: verify.Verification) -> dict[str, object]:
        names = declarations(task)
        fields = {"v": 1, "task": task_id(task), "claim": target, "phase": task.get("phase"), "declarations": names}
        title, body = pull_request_text(report, task, profile=self.profile, repository=self.s.repository,
                                        spec=self.s.agent, login=self.s.login, fields=fields)
        draft = self._draft
        branch = str(draft["branch"]) if draft else self.branch_name(task)
        tasks = self.task_list(max_age=TASKS_SECONDS)
        # The verified tree is what gets committed: the text repair below runs outside the worktree.
        verified_tree = check.tree
        taken_root = self.taken_root(base_tip)
        for attempt in range(2):
            try:
                # Before any of it leaves the machine: rendering sends it to GitHub, and the push precedes the text.
                refuse_secrets(title, body)
            except SecretError as error:
                return self.abandon(task, target, "withheld", str(error))
            named = tasks_named_by(self.profile, taken_root, tasks.items, title=title, body=body, branch=branch,
                                   body_html=lambda: self.github.render_markdown(self.s.repository, body),
                                   env=self.project_env(token=False))
            others = sorted(named - {task_id(task)})
            if not others:
                break
            if attempt:
                return self.abandon(task, target, "names-other-tasks",
                                    "the pull-request text would take other tasks: " + ", ".join(others[:10]))
            by_id = {task_id(item): item for item in tasks.items}
            other_names = sorted({name for other in others for name in declarations(by_id.get(other, {}))})
            _, fixed = self.agent_round("fix_text.md", {
                "task_block": "```json\n" + json.dumps(task, indent=1, sort_keys=True)[:20000] + "\n```",
                "findings": ", ".join(f"`{name}`" for name in other_names[:20]) or ", ".join(others[:10]),
            }, label=f"fixtext-{task_id(task)[:15]}", cwd=self.agent_workspace("fixtext-"))
            if gitops.tree_of_worktree(self.worktree) != verified_tree:
                return self.abandon(task, target, "changed-after-verification",
                                    "the text repair changed files after they were verified")
            report = {**report, **{key: value for key, value in fixed.items() if value and key != "status"}}
            title, body = pull_request_text(report, task, profile=self.profile, repository=self.s.repository,
                                            spec=self.s.agent, login=self.s.login, fields=fields)
        subject = str(report.get("commit_message") or title).strip().splitlines()[0][:200]
        message = subject + "\n\n" + f"Tasks: {task.get('article_id') or task_id(task)}"
        if self.s.co_author:
            message += "\n\n" + co_author_line(self.s.agent)
        sha = gitops.commit(self.worktree, message, author=self.s.author, tree=verified_tree)
        ok, detail = self.publish_ok(base=base_tip, head=sha, metadata={"branch": branch, "title": title, "body": body},
                                     public=(base_tip, *([str(draft["head"])] if draft else [])))
        if not ok:
            return self.abandon(task, target, "publish-check-failed", detail)
        if draft:
            number = int(draft["number"])
            # A ref holds the proof until the fork has it, then the hand-in record: whatever stops this attempt, a
            # later round finishes the hand-in from them.
            gitops.git(self.s.checkout, "update-ref", f"{PROOF_REF}{number}", sha)
            self.state.update_pr(number, handin={"claim": draft["head"], "proof": sha, "title": title, "body": body})
            self._pushed, self._draft = True, None  # the draft keeps the claim; nothing here closes it any more
            with self.state.lock(f"pr-{number}"):
                return {**self.hand_in(number), "head": sha, "verify": check.brief()}
        fresh = self.task_list(max_age=0)
        if task_id(task) not in {task_id(item) for item in fresh.free}:
            return self.abandon(task, target, "taken-before-push",
                                "another pull request took the task, or it is no longer ready", record=False)
        if not draft and self.claim_branch_held(task, branch):
            return self.abandon(task, target, "claimed-by-branch", f"{branch} exists already: a claim holds the task")
        if self.s.dry_run:
            self.release(target, "dry run")
            self.state.event("dry-run-ready", task=task_id(task), branch=branch, head=sha, title=title)
            (self.state.worker_dir() / f"dry-run-{task_id(task)}.md").write_text(f"# {title}\n\n{body}", encoding="utf-8")
            return {"outcome": "dry-run-ready", "branch": branch, "head": sha, "worktree": str(self.worktree)}
        tag = hashlib.sha1(json.dumps(self.origin()).encode()).hexdigest()[:10]
        pending = self.state.root / "pending" / f"{tag}-{slug(branch, 80)}.json"
        self.state.write_json(pending, {"branch": branch, "title": title, "body": body, "task": task_id(task),
                                        "claim": target, "head": sha, "worker": self.s.worker_id, "at": time.time(),
                                        "declarations": names, "phase": task.get("phase"), **self.origin()})
        url = gitops.remote_url(self.s.push_repository)
        try:
            gitops.safe_push(self.worktree, url=url, commit_sha=sha, branch=branch, old=None,
                             prefix=self.prefix_of(branch), protected=self.protected(), gh=self.github.gh, env=self.env)
        except GitError:
            # The push may have landed even so: keep the claim and let recover_pending look.
            self._pushed = True
            raise
        self._pushed = True
        self.state.event("pushed", task=task_id(task), branch=branch, head=sha)
        # A lost response leaves the pending record, and with it the claim, for recover_pending to reconcile.
        number, link = self.open_pull_request(branch, title, body)
        self.after_open(number, link, task, target, branch, sha, names)
        pending.unlink(missing_ok=True)
        return {"outcome": "pr-opened", "pr": number, "url": link, "branch": branch, "head": sha,
                "verify": check.brief()}

    def taken_root(self, base_tip: str) -> Path:
        """A copy of the directory of the profile's ``taken_module`` at the base commit (never the agent's edit),
        made once per base commit."""

        if not self.profile.taken_module:
            return self.worktree
        root = self.scratch / "taken"
        if self._taken_at != base_tip or not root.is_dir():
            parent = Path(self.profile.taken_module).parent.as_posix()
            gitops.export_tree(self.s.checkout, base_tip, "" if parent == "." else parent, root)
            self._taken_at = base_tip
        return root

    def taken_by(self, pulls: Sequence[Mapping[str, object]],
                 items: Sequence[Mapping[str, object]]) -> dict[str, list[int]]:
        """The ids of the tasks that ``pulls`` (pull requests or claim issues) take, by the project's rule
        (``taken_module``, run once in a process without credentials) or by naming an article id."""

        if not pulls:
            return {}
        if self.profile.taken_module:
            return run_taken(self.taken_root(self.fetch_base()), self.profile.taken_module, items, pulls,
                             env=self.project_env(token=False))
        return generic_taken(items, pulls)

    def open_draft(self, task: dict[str, object], target: str, base_tip: str) -> dict[str, object] | None:
        """Claim the task at once with a draft pull request whose branch holds one empty commit on the base tip;
        ``None`` once it is open (``self._draft``), else the attempt's result. An older open pull request or claim
        issue that takes the task wins: the first claim stands."""

        names = declarations(task)
        fields = {"v": 1, "task": task_id(task), "claim": target, "phase": task.get("phase"), "declarations": names}
        report = {"pr_body": "This draft claims the task below while the worker loop works on it. The loop marks it "
                             "ready for review once its change passes the loop's checks, and closes it if the attempt "
                             "stops."}
        title, body = pull_request_text(report, task, profile=self.profile, repository=self.s.repository,
                                        spec=self.s.agent, login=self.s.login, fields=fields)
        branch = self.branch_name(task)
        if self.claim_branch_held(task, branch):
            return self.abandon(task, target, "claimed-by-branch", f"{branch} exists already: a claim holds the task")
        tree = gitops.git(self.worktree, "rev-parse", f"{base_tip}^{{tree}}").stdout.strip()
        sha = gitops.commit(self.worktree, f"Claim: {title}\n\nTasks: {task.get('article_id') or task_id(task)}",
                            author=self.s.author, tree=tree)
        ok, detail = self.publish_ok(base=base_tip, head=sha, metadata={"branch": branch, "title": title, "body": body},
                                     public=(base_tip,))
        if not ok:
            return self.abandon(task, target, "publish-check-failed", detail)
        tag = hashlib.sha1(json.dumps(self.origin()).encode()).hexdigest()[:10]
        pending = self.state.root / "pending" / f"{tag}-{slug(branch, 80)}.json"
        self.state.write_json(pending, {"branch": branch, "title": title, "body": body, "task": task_id(task),
                                        "claim": target, "head": sha, "worker": self.s.worker_id, "at": time.time(),
                                        "declarations": names, "phase": task.get("phase"), "draft": True,
                                        **self.origin()})
        try:
            gitops.safe_push(self.worktree, url=gitops.remote_url(self.s.push_repository), commit_sha=sha,
                             branch=branch, old=None, prefix=self.prefix_of(branch), protected=self.protected(),
                             gh=self.github.gh, env=self.env)
        except GitError:
            self._pushed = True  # it may have landed: recover_pending looks
            raise
        self._pushed = True
        owner = self.s.push_repository.split("/", 1)[0]
        number, link = self.github.create_pull_request(self.s.repository, base=self.s.base_branch,
                                                       head=f"{owner}:{branch}", title=title, body=body, draft=True)
        self.after_open(number, link, task, target, branch, sha, names)
        self.record_draft(number, sha, title, body, self.s.worker_id)
        pending.unlink(missing_ok=True)
        # From here the draft is the claim: an attempt that stops before its proof closes it (or a later round does).
        self._pushed = False
        self._draft = {"number": number, "branch": branch, "head": sha}
        marker_file = self.state.root / "attempts" / f"{self.s.worker_id}.json"
        self.state.write_json(marker_file, {**self.state.read_json(marker_file, {}), "pr": number})  # type: ignore[dict-item]
        # GitHub's creation time, never this machine's: a claim issue opened meanwhile is younger.
        verdict, _ = self.still_ours(task, number, self.github.pull_request(self.s.repository, number).get("created_at"))
        if verdict == "older":  # anything else: the final check, before the draft is handed in, decides
            return self.abandon(task, target, "claimed-by-older", "an older claim takes the task", record=False)
        gitops.reset_worktree(self.worktree, sha)
        return None

    def expect(self, pr: Mapping[str, object], head: str, text: str) -> str:
        """Why ``pr``, a direct read, is not the loop's draft at ``head`` whose title and body have the key
        ``text``, open, on the base branch and out of the merge queue; ``""`` when it is. Each hand-in write goes
        out only while this holds on a read made right before it: the claim stage's (``expect_claim``: the claim
        commit and the opening text) or the proof stage's (``expect_proof``: the proof and the recorded text)."""

        problem = self.still(pr, head, draft=True)
        if not problem and text_key(pr.get("title"), pr.get("body")) != text:
            problem = "its title or body changed"
        return problem

    def fork_at(self, pr: Mapping[str, object], sha: str) -> bool:
        """Whether the draft's branch on the fork (the recorded one, which ``pr`` must name) is at ``sha``: checked
        with the pull request's read before each write that means "at this commit", as GitHub's read may lag."""

        branch = str(self.state.pr_record(int(pr["number"])).get("branch") or pr.get("branch") or "")
        return pr.get("branch") == branch and gitops.remote_branch(
            gitops.remote_url(self.s.push_repository), branch, gh=self.github.gh, env=self.env) == sha

    def hand_in(self, number: int) -> dict[str, object]:
        """One idempotent step of a draft's hand-in, decided from direct reads of the pull request alone, whatever
        step a crash or an error stopped; the caller holds its lock. The table is in work-loop.md:

        - no hand-in record, the claim draft unchanged: the attempt failed, so close the empty draft;
        - a record, the claim draft unchanged: push the proof (leased) while the fork's branch is at the claim
          commit and the proof can be read here; if the branch holds the proof already, GitHub lags: wait;
        - the proof with the opening text: set the recorded title and body;
        - the proof with the recorded text, still a draft: one picker run decides, then a fresh read: an older
          claimant closes the draft (the proof stays on its branch), no answer waits, and free marks it ready;
        - the proof with the recorded text, ready: a ready-mark whose answer was lost; record it;
        - anything else, on the round's first read, is someone else's change: the operator's, and nothing is
          written. After a write of the loop's own, a read that does not show the next state means wait.

        An error leaves the draft open for a later round. A draft with a hand-in record is closed only for an
        older claim; one without, only while it is the unchanged empty claim draft."""

        out: dict[str, object] = {"phase": "author", "pr": number}
        record = self.state.pr_record(number)
        plan = record.get("handin") if isinstance(record.get("handin"), dict) else None
        claim, opening = str(record.get("claim_head") or ""), str(record.get("claim_text") or "")
        step, wrote = "", False

        def read() -> dict[str, object]:
            return self.github.pull_request(self.s.repository, number)

        def at_proof(pr: Mapping[str, object]) -> bool:
            # The fork has the proof: the local ref that held it goes (only if it still names that proof).
            landed = self.fork_at(pr, proof)
            if landed:
                gitops.git(self.s.checkout, "update-ref", "-d", f"{PROOF_REF}{number}", proof, check=False)
            return landed

        try:
            pr = read()
            if pr.get("state") != "OPEN":
                return {**out, "outcome": "gone"}  # recorded with the other closed ones (notice_closed)
            if plan is None:
                if self.expect(pr, claim, opening):
                    return self.leave(number, pr, out)
                step = "close"
                closed = self.close_claim(number, claim, opening, DRAFT_CLOSED)
                return {**out, "outcome": "draft-closed" if closed else "waiting"}
            proof, final = str(plan["proof"]), text_key(plan.get("title"), plan.get("body"))
            if pr.get("head") == claim:
                if self.expect(pr, claim, opening):
                    return self.leave(number, pr, out)
                branch = gitops.remote_branch(gitops.remote_url(self.s.push_repository), str(pr["branch"]),
                                              gh=self.github.gh, env=self.env)
                if branch != claim:
                    # The proof already (GitHub has not caught up), or someone's push: the next round decides.
                    if branch == proof:
                        gitops.git(self.s.checkout, "update-ref", "-d", f"{PROOF_REF}{number}", proof, check=False)
                    return {**out, "outcome": "waiting", "detail": f"its branch is at {branch}"}
                if gitops.git(self.s.checkout, "cat-file", "-e", f"{proof}^{{commit}}", check=False).returncode:
                    return {**out, "outcome": "waiting", "detail": "the proof cannot be read here"}
                protected = self.protected()
                if self.expect(read(), claim, opening):
                    return {**out, "outcome": "waiting"}
                step = "push"
                gitops.safe_push(self.s.checkout, url=gitops.remote_url(self.s.push_repository), commit_sha=proof,
                                 branch=str(pr["branch"]), old=claim, prefix=self.prefix_of(str(pr["branch"])),
                                 protected=protected,
                                 gh=self.github.gh, env=self.env)
                step, wrote = "", True
                # safe_push read the branch back at the proof: the ref that held it goes.
                gitops.git(self.s.checkout, "update-ref", "-d", f"{PROOF_REF}{number}", proof, check=False)
                self.state.update_pr(number, pushed_head=proof)
                self.state.event("pushed", pr=number, head=proof)
                self.invalidate_pull_requests()
                pr = read()
            if not self.expect(pr, proof, opening):
                if not at_proof(pr):
                    return {**out, "outcome": "pushed" if wrote else "waiting", "detail": "its branch is elsewhere"}
                step = "text"
                self.github.update_pull_request(self.s.repository, number, title=str(plan["title"]),
                                                body=str(plan["body"]))
                step, wrote = "", True
                pr = read()
            if not self.expect(pr, proof, final):
                verdict, why = self.still_ours({"article_id": record.get("task")}, number, pr.get("created_at"))
                pr = read()  # afresh after the picker, on both paths
                if self.expect(pr, proof, final) or not at_proof(pr):
                    return {**out, "outcome": "pushed" if wrote else "waiting"}
                if verdict == "unknown":
                    self.state.update_pr(number, waiting_for=why)
                    return {**out, "outcome": "pushed" if wrote else "waiting", "detail": why}
                if verdict == "older":
                    step = "close"
                    closed = self.close_claim(number, proof, final, DRAFT_REASONS["claimed-by-older"])
                    return {**out, "outcome": "claimed-by-older" if closed else "waiting"}
                step = "ready"
                self.github.mark_ready(str(pr["id"]))
                self.state.update_pr(number, published=True, published_at=utc_now(), waiting_for=None)
                self.state.event("draft-ready", pr=number, head=proof)
                self.invalidate_pull_requests()
                return {**out, "outcome": "pr-opened"}
            if (self.owns(pr) and pr.get("head") == proof and not pr.get("draft")
                    and text_key(pr.get("title"), pr.get("body")) == final):
                self.state.update_pr(number, published=True, published_at=utc_now())
                return {**out, "outcome": "pr-opened"}
            if wrote:
                return {**out, "outcome": "pushed"}  # the loop's own write, not visible yet: the next round decides
            return self.leave(number, pr, out)
        except (GitHubError, GitError, TaskError) as error:
            self.state.event("hand-in-waits", pr=number, step=step or None, error=str(error)[-300:])
            outcome = "unknown" if step else "pushed" if wrote else "waiting"
            return {**out, "outcome": outcome, **({"step": step} if step else {}), "detail": str(error)[-300:]}

    def leave(self, number: int, pr: Mapping[str, object], out: dict[str, object]) -> dict[str, object]:
        """A draft that is none of the hand-in's states: someone else changed it, so it is the operator's."""

        self.needs_operator(number, f"its head ({pr.get('head')}), state or text is not the loop's")
        return {**out, "outcome": "operator"}

    def needs_operator(self, number: int, reason: str) -> None:
        if not self.state.pr_record(number).get("needs_operator"):
            self.state.update_pr(number, needs_operator=reason)
            self.state.event("needs-operator", pr=number, reason=reason)

    def close_draft(self, reason: str) -> None:
        """Close the attempt's empty draft when the attempt stops before its proof, saying why in a fixed
        sentence; an error leaves it to a later round's hand-in, which closes it while unchanged."""

        draft, self._draft = self._draft, None
        if draft:
            number = int(draft["number"])
            try:
                self.close_claim(number, str(draft["head"]), str(self.state.pr_record(number).get("claim_text") or ""),
                                 reason)
            except (GitHubError, GitError) as error:
                self.state.event("draft-close-failed", pr=number, error=str(error)[-500:])

    def close_claim(self, number: int, head: str, text: str, reason: str) -> bool:
        """Close the loop's draft while a direct read shows it at ``head`` with the text key ``text`` (see
        :meth:`expect`): comment why, read it again, and close it only if it still is; whether it closed it."""

        pr = self.github.pull_request(self.s.repository, number)
        if self.expect(pr, head, text) or not self.fork_at(pr, head):
            return False
        if not self.posted(pr, closed=True):
            self.github.comment(self.s.repository, number,
                                f"Closing this draft: {reason}.\n\n" + marker({"closed": True}))
            pr = self.github.pull_request(self.s.repository, number)
        if self.expect(pr, head, text) or not self.fork_at(pr, head):
            return False
        self.github.update_pull_request(self.s.repository, number, state="closed")
        self.state.event("draft-closed", pr=number, reason=reason)
        self.invalidate_pull_requests()
        record = self.state.pr_record(number)
        if record.get("claim") and not record.get("claim_released"):
            self.release(str(record["claim"]), reason, owner=record.get("worker"), pr=number,
                         board_repository=record.get("claims_repo"))
        return True

    def tend_drafts(self) -> dict[str, object] | None:
        """The author job's drafts whose attempt is gone, found by their records (a search may lag): one hand-in
        step each; the round ends with the first that writes."""

        busy = set(self.attempts_in_flight())
        for path in sorted((self.state.root / "prs").glob("*.json")):
            record = self.state.read_json(path, {})
            if (not isinstance(record, dict) or not record.get("draft_claim") or record.get("published")
                    or record.get("closed") or record.get("needs_operator") or not isinstance(record.get("number"), int)
                    or str(record.get("push_repository") or "").lower() != self.s.push_repository.lower()
                    or str(record.get("attempt_worker") or "") in busy):
                continue
            with self.state.try_lock(f"pr-{record['number']}") as held:
                result = self.hand_in(int(record["number"])) if held else {"outcome": "busy"}
            if result["outcome"] in ("pr-opened", "pushed", "claimed-by-older", "draft-closed", "unknown"):
                return result
        return None

    def open_pull_request(self, branch: str, title: str, body: str) -> tuple[int, str]:
        owner = self.s.push_repository.split("/", 1)[0]
        return self.github.create_pull_request(self.s.repository, base=self.s.base_branch, head=f"{owner}:{branch}",
                                               title=title, body=body)

    def record_draft(self, number: int, head: str, title: object, body: object, worker: str) -> None:
        """Record the loop's claim draft: its empty claim commit and opening text, which the hand-in expects. The
        same on a normal open and on recovery."""

        self.state.update_pr(number, draft_claim=True, claim_head=head, claim_text=text_key(title, body),
                             attempt_worker=worker)

    def journal_matches(self, pr: Mapping[str, object], data: Mapping[str, object]) -> str:
        """Why ``pr``, a direct read, is not the pull request a pending journal ``data`` opened, unchanged; ``""``
        when it is: open, the loop's, on its branch at its commit, with its title and body and draft flag."""

        if pr.get("state") != "OPEN" or not self.owns(pr) or pr.get("branch") != data.get("branch"):
            return "it is closed, or not the loop's on that branch"
        if pr.get("head") != data.get("head") or bool(pr.get("draft")) != bool(data.get("draft")):
            return "its head or draft state changed"
        if text_key(pr.get("title"), pr.get("body")) != text_key(data.get("title"), data.get("body")):
            return "its title or body changed"
        return ""

    def after_open(self, number: int, link: str, task: Mapping[str, object], target: str, branch: str, sha: str,
                   names: Sequence[str], owner: str | None = None) -> None:
        """Record an opened pull request once; ``owner`` is the worker holding its claim (default: this one)."""

        owner = owner or self.s.worker_id
        self.state.event("pr-opened", pr=number, url=link, task=task_id(task), branch=branch, head=sha)
        self.state.update_pr(number, task=task_id(task), claim=target, branch=branch, opened_at=utc_now(),
                             pushed_head=sha,
                             phase=task.get("phase"), declarations=list(names), agent=self.s.agent.label,
                             worker=owner, url=link, push_repository=self.s.push_repository,
                             claims_repo=str(self.s.claims_repo))
        board = self.board if owner == self.s.worker_id else self.board_for(owner)
        try:
            board.acquire(author_claim_key(target), note=json.dumps(
                {"worker": owner, "task": task_id(task), "since": utc_now(), "pr": number}, sort_keys=True),
                target=target)
        except (ClaimTransportError, ValueError) as error:
            self.state.event("claim-note-failed", pr=number, error=str(error)[-500:])
        if self.s.labels:
            self.github.add_labels(self.s.repository, number, self.s.labels)
        self.invalidate_pull_requests()

    def recover_pending(self) -> dict[str, object] | None:
        """Reconcile one branch whose push succeeded but whose pull request was never opened, opening it, and
        end the round with it; ``None`` when there is none."""

        for path in (self.state.root / "pending").glob("*.json"):
            data = self.state.read_json(path, {})
            # Another operator's, or another fork's, publication is theirs to reconcile.
            if not isinstance(data, dict) or not self.mine(data) or time.time() - float(data.get("at", 0)) < 600:
                continue
            with self.state.try_lock("pending-" + path.stem) as held:
                if not held or not path.exists():
                    continue
                branch = str(data.get("branch") or "")
                owner = self.s.push_repository.split("/", 1)[0]
                task = {"article_id": data.get("task"), "phase": data.get("phase")}
                # The claim stays with the worker that pushed, whoever reconciles.
                holder = str(data.get("worker") or self.s.worker_id)
                existing = self.github.find_pull_request(self.s.repository, f"{owner}:{branch}")
                if existing is not None:
                    # Opened after all: finish its bookkeeping once, if it is still what this journal opened.
                    number = int(existing["number"])
                    problem = self.journal_matches(self.github.pull_request(self.s.repository, number), data)
                    if problem:
                        path.rename(path.with_suffix(".operator"))
                        self.state.event("pending-handed-off", pr=number, branch=branch, reason=problem)
                        continue
                    if not self.state.pr_record(number).get("opened_at"):
                        self.after_open(number, str(existing.get("url") or ""), task, str(data.get("claim")), branch,
                                        str(data.get("head")), list(data.get("declarations") or []), owner=holder)
                    if data.get("draft"):
                        # Its attempt stopped: the next round closes the unchanged draft (tend_drafts).
                        self.record_draft(number, str(data.get("head")), data.get("title"), data.get("body"), holder)
                elif data.get("draft"):
                    # A claim branch whose draft never opened: its attempt stopped, so its claim goes.
                    if data.get("claim"):
                        self.release(str(data["claim"]), "the draft claiming it never opened", owner=holder)
                elif gitops.remote_branch(gitops.remote_url(self.s.push_repository), branch,
                                          gh=self.github.gh, env=self.env) == data.get("head"):
                    try:
                        number, link = self.open_pull_request(branch, str(data["title"]), str(data["body"]))
                    except SecretError:
                        # The same text would be refused every round: it waits for the operator.
                        path.rename(path.with_suffix(".withheld"))
                        self.state.event("pending-withheld", branch=branch)
                        continue
                    self.after_open(number, link, task, str(data.get("claim")), branch, str(data.get("head")),
                                    list(data.get("declarations") or []), owner=holder)
                    path.unlink(missing_ok=True)
                    return {"phase": "author", "pr": number, "outcome": "pr-opened", "recovered": True}
                elif data.get("claim"):
                    self.release(str(data["claim"]), "the push of its branch did not land", owner=holder)
                path.unlink(missing_ok=True)
        return None

"""Ready tasks: where they come from, which are free, and which one a worker tries next.

A task is an ``autoform work list --json`` item (``autoform-work/v2``). A
profile may name a command that prints them, such as a project's own picker;
otherwise the loop runs ``autoform work list`` on the checkout and treats a
task as taken when an open pull request's title, body or branch names its
article id.
"""

from __future__ import annotations

import json
import random
import re
import sys
import tempfile
import urllib.request
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path

from .gitops import GitError, run_command
from .profile import Profile

ARTICLE_ID = re.compile(r"(?<![0-9A-Za-z])af_[0-9a-f]{24}(?![0-9A-Za-z])", re.IGNORECASE)


class TaskError(RuntimeError):
    pass


@dataclass(frozen=True, slots=True)
class TaskList:
    """Every ready task (``items``), the free ones, and where they came from."""

    items: tuple[dict[str, object], ...]
    free: tuple[dict[str, object], ...]
    source: str
    commit: str | None = None
    taken: int = 0
    #: The numbers of the pull requests (or issues) that take each taken task, by task id; ``None`` when the
    #: picker did not say.
    claims: dict[str, list[int]] | None = None


def task_id(task: Mapping[str, object]) -> str:
    return str(task.get("article_id") or task.get("node_id") or "")


def claim_target(task: Mapping[str, object]) -> str:
    return str(task.get("claim_target") or task.get("article_id") or task.get("node_id") or "")


def declarations(task: Mapping[str, object]) -> list[str]:
    return [
        str(target["declaration"])
        for target in task.get("lean_targets") or []  # type: ignore[union-attr]
        if isinstance(target, Mapping) and target.get("declaration")
    ]


def _items(data: object, source: str) -> list[dict[str, object]]:
    if isinstance(data, dict) and isinstance(data.get("items"), list):
        data = data["items"]
    if not isinstance(data, list) or not all(isinstance(item, dict) for item in data):
        raise TaskError(f"{source} is not a task list (`autoform work list --json` items)")
    return [item for item in data if item.get("ready", True) and task_id(item)]


def read_task_file(source: str, *, timeout: float = 120) -> object:
    """JSON from a file or an HTTPS URL, or a JSON Lines task list read as one object (see ``json_lines_tasks``)."""

    try:
        if re.match(r"https?://", source):
            with urllib.request.urlopen(source, timeout=timeout) as response:  # noqa: S310 - https task lists
                text = response.read().decode("utf-8")
        else:
            text = Path(source).read_text(encoding="utf-8")
        try:
            return json.loads(text)
        except ValueError:
            listed = json_lines_tasks(text)
            if listed is None:
                raise
            return listed
    except (OSError, ValueError) as error:
        raise TaskError(f"cannot read the task list {source}: {error}") from None


def json_lines_tasks(text: str) -> dict[str, object] | None:
    """A JSON Lines task list, such as a committed snapshot of ``autoform work list --json``: a header object on the
    first line, then one task object a line. It reads as the header with the tasks as its ``items``, and with the
    header's ``autoform_schema``, when it gives one, as its ``schema``. None for any other text."""

    lines = text.splitlines()
    try:
        records = [json.loads(line) for line in lines]
    except ValueError:
        return None
    if not records or not all(isinstance(record, dict) for record in records) or "items" in records[0]:
        return None
    header = dict(records[0])
    if isinstance(header.get("autoform_schema"), str):
        header["schema"] = header["autoform_schema"]
    return {**header, "items": records[1:]}


def names_article_id(texts: Iterable[str], article_id: str) -> bool:
    wanted = article_id.lower()
    return any(match.group(0).lower() == wanted for text in texts for match in ARTICLE_ID.finditer(text))


def generic_taken(items: Sequence[Mapping[str, object]], pulls: Sequence[Mapping[str, object]]) -> dict[str, list[int]]:
    """The numbers of the pull requests that take each task by naming its article id in their title, body or
    branch, by task id."""

    by_article = {str(item.get("article_id") or "").lower(): task_id(item) for item in items if item.get("article_id")}
    held: dict[str, list[int]] = {}
    for pull in pulls:
        for text in (pull.get("title"), pull.get("body"), pull.get("branch")):
            for match in ARTICLE_ID.finditer(text if isinstance(text, str) else ""):
                task = by_article.get(match.group(0).lower())
                if task is not None and pull.get("number") not in held.setdefault(task, []):
                    held[task].append(pull.get("number"))  # type: ignore[arg-type]
    return held


def load_tasks(
    profile: Profile,
    checkout: Path,
    *,
    tasks_override: str | None,
    env: Mapping[str, str],
    open_pulls: Callable[[], Sequence[Mapping[str, object]]],
    timeout: float = 900,
) -> TaskList:
    """The ready tasks and the free ones, from the profile's command or from ``autoform work list``."""

    if profile.task_command:
        command = list(profile.task_command)
        source = tasks_override or profile.task_source
        snapshot: object = None
        with tempfile.TemporaryDirectory(prefix="autoform-work-tasks-") as scratch:
            if source:
                if not profile.tasks_option:
                    raise TaskError("--tasks needs a profile whose [tasks] tasks_option says how to pass it")
                # Read once: the picker and the loop read the same list, which may be republished meanwhile.
                snapshot = read_task_file(source)
                copy = Path(scratch) / "tasks.json"
                copy.write_text(json.dumps(snapshot), encoding="utf-8")
                command += [profile.tasks_option, str(copy)]
            result = run_command(command, cwd=checkout, env=env, timeout=timeout)
        if result.returncode != 0:
            raise TaskError(f"the task command failed: {(result.stderr or result.stdout).strip()[-2000:]}")
        try:
            data = json.loads(result.stdout)
        except ValueError:
            raise TaskError("the task command did not print JSON") from None
        if isinstance(data, dict) and isinstance(data.get("next"), list):
            # A picker that already left out taken tasks, such as atlas-lean's next_task.py --json.
            free = _items(data["next"], "the task command's next list")
            if snapshot is None and data.get("tasks"):
                snapshot = read_task_file(str(data["tasks"]))
                if not isinstance(snapshot, dict) or snapshot.get("commit") != data.get("commit"):
                    raise TaskError("the task list changed between the picker's read and the loop's")
            items = _items(snapshot, str(source or data.get("tasks"))) if snapshot is not None else free
            by_node = {str(item.get("node_id")): task_id(item) for item in items}
            rows = data.get("taken_by")
            # Who takes each task, from the same list; unknown (None) when the picker does not say, names a task
            # that list does not hold, twice, or with no positive pull request numbers, or calls one free and taken.
            claims = None
            if isinstance(rows, list) and all(
                    isinstance(row, dict) and str(row.get("node_id")) in by_node
                    and isinstance(row.get("pull_requests"), list) and row["pull_requests"]
                    and all(type(number) is int and number > 0 for number in row["pull_requests"]) for row in rows
            ) and len({str(row["node_id"]) for row in rows}) == len(rows):
                claims = {by_node[str(row["node_id"])]: list(row["pull_requests"]) for row in rows}
                if set(claims) & {task_id(item) for item in free}:
                    claims = None
            return TaskList(
                items=tuple(items), free=tuple(free), source=str(source or data.get("tasks") or "task command"),
                commit=str(data.get("commit") or "") or None, taken=int(data.get("taken") or 0), claims=claims,
            )
        items = _items(data, "the task command's output")
        commit = str(data.get("source_revision") or data.get("commit") or "") if isinstance(data, dict) else ""
        source = "task command"
    else:
        if tasks_override:
            data = read_task_file(tasks_override)
            source = tasks_override
        else:
            result = run_command(
                # Isolated (-I): the project checkout it runs in must not supply the engine.
                [sys.executable, "-I", "-m", "autoform_cli", "work", "list", str(checkout), "--json"],
                cwd=checkout, env=env, timeout=timeout,
            )
            if result.returncode != 0:
                raise TaskError(f"`autoform work list` failed: {(result.stderr or result.stdout).strip()[-2000:]}")
            try:
                data = json.loads(result.stdout)
            except ValueError:
                raise TaskError("`autoform work list --json` did not print JSON") from None
            source = "autoform work list"
        items = _items(data, source)
        commit = str(data.get("source_revision") or data.get("commit") or "") if isinstance(data, dict) else ""
    claims = generic_taken(items, open_pulls())
    free = [item for item in items if task_id(item) not in claims]
    return TaskList(items=tuple(items), free=tuple(free), source=source, commit=commit or None, taken=len(claims),
                    claims=claims)


def candidates(
    tasks: Sequence[Mapping[str, object]],
    *,
    phases: Iterable[str],
    skip: Iterable[str] = (),
    only: str | None = None,
    rng: random.Random | None = None,
    limit: int | None = 25,
) -> list[dict[str, object]]:
    """Up to ``limit`` free tasks to try, in a random order, so that independent workers rarely pick the same."""

    allowed, skipped = set(phases), set(skip)
    pool = [
        dict(task)
        for task in tasks
        if task.get("phase") in allowed
        and task_id(task) not in skipped
        and claim_target(task) not in skipped
        and (only is None or only in (task.get("article_id"), task.get("node_id")))
    ]
    (rng or random.Random()).shuffle(pool)
    return pool if limit is None else pool[:limit]


_TAKEN = """
import importlib.util, json, sys
spec = importlib.util.spec_from_file_location("autoform_work_taken", sys.argv[1])
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
with open(sys.argv[2], encoding="utf-8") as handle:
    data = json.load(handle)
held = module.taken(data["items"], data["pulls"])
json.dump({str(node): list(held[node]) if isinstance(held, dict) else [] for node in held}, sys.stdout)
"""


def run_taken(root: Path, module_path: str, items: Sequence[Mapping[str, object]],
              pulls: Sequence[Mapping[str, object]], *, env: Mapping[str, str]) -> dict[str, list[int]]:
    """The numbers of the pulls that take each task, by task id, by the project's ``taken(items, pulls)``, such as atlas-lean's
    ``scripts/next_task.py``, run from ``root`` (a copy of the base commit) in a separate Python process that
    gets ``env`` (no credentials) and nothing else: one call for every pull request."""

    path = (root / module_path).resolve()
    if not path.is_relative_to(root.resolve()) or not path.is_file():
        raise TaskError(f"[tasks] taken_module {module_path} is not a file of the base commit")
    if not pulls:
        return {}
    with tempfile.TemporaryDirectory(prefix="autoform-work-taken-") as scratch:
        data = Path(scratch) / "input.json"
        data.write_text(json.dumps({"items": [dict(item) for item in items], "pulls": [dict(pull) for pull in pulls]}),
                        encoding="utf-8")
        try:
            done = run_command([sys.executable, "-I", "-c", _TAKEN, path, data], cwd=root, env=env, timeout=600)
        except GitError as error:
            raise TaskError(f"{module_path}: taken() did not run: {error}") from None
    try:
        held = json.loads(done.stdout) if done.returncode == 0 else None
    except ValueError:
        held = None
    if not isinstance(held, dict):
        raise TaskError(f"{module_path}: taken() failed: {(done.stderr or done.stdout)[-500:]}")
    by_node = {str(item.get("node_id")): task_id(item) for item in items}
    return {by_node.get(node, node): numbers for node, numbers in held.items()}


def tasks_named_by(
    profile: Profile,
    root: Path,
    items: Sequence[Mapping[str, object]],
    *,
    title: str,
    body: str,
    branch: str,
    body_html: Callable[[], str],
    env: Mapping[str, str],
) -> set[str]:
    """Ids of the tasks a pull request with this title, body and branch would take."""

    if profile.taken_module:
        pull = {"number": 0, "title": title, "body": body, "body_html": body_html(), "head": {"ref": branch}}
        return set(run_taken(root, profile.taken_module, items, [pull], env=env))
    return set(generic_taken(items, [{"number": 0, "title": title, "body": body, "branch": branch}]))

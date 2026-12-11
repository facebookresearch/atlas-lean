"""Reading a pull request's state: checks, the review bot's verdict, people's comments, and what to do next.

These functions take the plain data :func:`.github.normalize_pr` returns and
decide nothing by themselves about GitHub: the worker acts on their answer.
"""

from __future__ import annotations

import json
import re
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field

from .state import parse_time

# The hidden mark the loop puts in every comment and pull-request body it writes.
LOOP_MARK = "<!-- autoform-work"
_MARKER = re.compile(r"<!-- autoform-work (\{.*?\}) -->")
OK = frozenset({"SUCCESS", "SKIPPED", "NEUTRAL"})
CANCELLED = frozenset({"CANCELLED", "STALE"})
# A check waiting for a maintainer, such as a first-time contributor's workflow run that needs approval.
WAITING = frozenset({"ACTION_REQUIRED"})


@dataclass(frozen=True, slots=True)
class CheckSummary:
    """The latest checks of a head by outcome, as labels (``workflow / name``); ``failed_keys`` holds the failed
    checks' keys (workflow, name, app), which the base branch's failures are compared on."""

    pending: tuple[str, ...] = ()
    failed: tuple[str, ...] = ()
    cancelled: tuple[str, ...] = ()
    waiting: tuple[str, ...] = ()
    passed: tuple[str, ...] = ()
    missing_required: tuple[str, ...] = ()
    failed_keys: tuple[tuple[str, str, str], ...] = ()


@dataclass(frozen=True, slots=True)
class Action:
    """What a worker should do with one pull request: ``kind`` is ``human``, ``merge-base``, ``fix-review``,
    ``fix-ci``, ``park``, ``wait``, ``ready`` or ``closed``."""

    kind: str
    reason: str
    data: object = field(default=None, compare=False)


def parse_marker(body: object) -> dict[str, object]:
    """The fields of the loop's hidden marker in ``body``, or ``{}``: the last one, which the loop writes at the
    end of what it posts, after any text an agent wrote."""

    matches = _MARKER.findall(str(body or ""))
    if not matches:
        return {}
    try:
        data = json.loads(matches[-1])
    except ValueError:
        return {}
    return data if isinstance(data, dict) else {}


def latest_checks(pr: Mapping[str, object]) -> dict[tuple[str, str, str], dict[str, object]]:
    """The run of each check that counts, by workflow, name and producing app: one still queued or running (a
    re-run that has not started has no start time yet), else the latest to start. Two apps reporting a check of
    the same name are two checks."""

    latest: dict[tuple[str, str, str], dict[str, object]] = {}
    for check in pr.get("checks") or []:  # type: ignore[union-attr]
        key = (str(check.get("workflow") or ""), str(check.get("name") or ""), str(check.get("app") or ""))
        held = latest.get(key)
        running, held_running = check.get("status") != "COMPLETED", held is not None and held.get("status") != "COMPLETED"
        if (
            held is None
            or (running and not held_running)
            or (running == held_running and str(check.get("started_at") or "") >= str(held.get("started_at") or ""))
        ):
            latest[key] = check
    return latest


def check_label(key: tuple[str, ...]) -> str:
    return f"{key[0]} / {key[1]}" if key[0] else key[1]


def summarize_checks(
    pr: Mapping[str, object], *, required: Iterable[str | tuple[str, int | None]] | None = None,
    ignore: Iterable[object] = (),
) -> CheckSummary:
    """Sort the latest checks into pending, failed, cancelled, waiting and passed, leaving out those ``ignore``
    names or keys. A required check with no run yet counts as missing."""

    ignored = set(ignore)
    buckets: dict[str, list[str]] = {"pending": [], "failed": [], "cancelled": [], "waiting": [], "passed": []}
    failed_keys: list[tuple[str, str, str]] = []
    seen: set[str] = set()
    for key, check in sorted(latest_checks(pr).items()):
        if key[1] in ignored or key in ignored:
            continue
        seen.add(key[1])
        status, conclusion = str(check.get("status") or ""), str(check.get("conclusion") or "")
        if status != "COMPLETED":
            bucket = "pending"
        elif conclusion in OK:
            bucket = "passed"
        elif conclusion in CANCELLED:
            bucket = "cancelled"
        elif conclusion in WAITING:
            bucket = "waiting"
        else:
            bucket = "failed"
            failed_keys.append(key)
        buckets[bucket].append(check_label(key))
    # A required check is ``name`` or ``(name, app id)``: then only a run by that GitHub App counts.
    producers: dict[str, set[object]] = {}
    for key, check in latest_checks(pr).items():
        producers.setdefault(key[1], set()).add(check.get("app"))
    missing = tuple(sorted({
        name for name, app in (item if isinstance(item, tuple) else (item, None) for item in (required or ()))
        if name not in ignored and (name not in seen or (app is not None and app not in producers.get(name, set())))
    }))
    return CheckSummary(**{name: tuple(values) for name, values in buckets.items()}, missing_required=missing,
                        failed_keys=tuple(failed_keys))


def review_verdict(
    pr: Mapping[str, object], *, bot: str | None, markers: Iterable[str] = (), commit: str | None = None
) -> dict[str, object] | None:
    """The review bot's latest approving or change-requesting review, of ``commit`` when one is given; ``None``
    without a bot."""

    if not bot:
        return None
    login = bot.removesuffix("[bot]")
    wanted = tuple(markers)
    verdicts = [
        review
        for review in pr.get("reviews") or []  # type: ignore[union-attr]
        if str(review.get("author") or "").removesuffix("[bot]") == login
        and review.get("state") in ("APPROVED", "CHANGES_REQUESTED")
        and (not wanted or any(marker in str(review.get("body") or "") for marker in wanted))
        and (commit is None or review.get("commit") == commit)
    ]
    return max(verdicts, key=lambda review: parse_time(review.get("submitted_at"))) if verdicts else None


def human_comments(
    pr: Mapping[str, object], *, handled: Iterable[str] = (), bots: Iterable[str] = ()
) -> list[dict[str, object]]:
    """People's comments the loop has not handled: not a bot's, not one the loop wrote, not a resolved thread, and
    not the text of an approval, which is a verdict rather than a request."""

    done, extra = set(handled), set(bots)
    return [
        comment
        for comment in pr.get("comments") or []  # type: ignore[union-attr]
        if not comment.get("bot")
        and str(comment.get("author") or "") not in extra
        # What a loop wrote asks for nothing, except another worker's review that requests changes.
        and (LOOP_MARK not in str(comment.get("body") or "")
             or parse_marker(comment.get("body")).get("review") == "change requested")
        and comment.get("id") not in done
        and not (comment.get("kind") == "line" and comment.get("resolved"))
        and not (comment.get("kind") == "review" and comment.get("state") == "APPROVED")
    ]


def advisory_checks(pr: Mapping[str, object], required: Iterable[str | tuple[str, int | None]] | None,
                    extra: Iterable[str] = ()) -> list[tuple[str, str, str]]:
    """The keys of the checks that are not counted: when the base branch requires checks, every check that is
    neither required (by name, and by its GitHub App when the rule names one) nor named in ``extra`` (the review
    bot's) is advisory; when it requires none, every check counts."""

    wanted = [item if isinstance(item, tuple) else (item, None) for item in (required or ())]
    if not wanted:
        return []
    keep = set(extra)
    return sorted(key for key in latest_checks(pr) if key[1] not in keep
                  and not any(key[1] == name and (app is None or key[2] == str(app)) for name, app in wanted))


def merge_ready(pr: Mapping[str, object], checks: CheckSummary, verdict: Mapping[str, object] | None, *,
                review_bot: str | None) -> tuple[bool, str]:
    """Whether a maintainer could merge the head as it is, and if not, what it waits for. ``checks`` covers
    the checks that count (see advisory_checks), the review bot's own included, and ``verdict`` is the bot's latest
    verdict on the head."""

    if pr.get("draft"):
        return False, "draft"
    if pr.get("checks_complete") is False:
        return False, "GitHub lists more checks than one read returns"
    if pr.get("checks_commit") and pr.get("checks_commit") != pr.get("head"):
        return False, "the checks GitHub returned are for another commit than the head"
    if not (checks.pending or checks.failed or checks.cancelled or checks.waiting or checks.passed):
        return False, "waiting for checks: none has reported on the head yet"
    if checks.pending or checks.missing_required:
        return False, "waiting for checks: " + ", ".join(checks.pending + checks.missing_required)
    if checks.waiting:
        return False, "waiting for a maintainer to approve workflow runs: " + ", ".join(checks.waiting)
    if checks.failed:
        return False, "failed checks: " + ", ".join(checks.failed)
    if checks.cancelled:
        return False, "cancelled checks need a re-run: " + ", ".join(checks.cancelled)
    if review_bot:
        if verdict is None:
            return False, f"waiting for {review_bot}'s review of the head"
        if verdict.get("state") != "APPROVED":
            return False, f"{review_bot} requested changes"
    if pr.get("mergeable") != "MERGEABLE":
        return False, f"GitHub reports mergeable={pr.get('mergeable') or 'UNKNOWN'}"
    return True, "merge-ready"


def next_action(
    pr: Mapping[str, object],
    record: Mapping[str, object],
    *,
    required: Iterable[str | tuple[str, int | None]] | None,
    review_bot: str | None,
    review_markers: Iterable[str] = (),
    review_checks: Iterable[str] = (),
    base_failures: Iterable[object] = (),
    bots: Iterable[str] = (),
    max_repairs: int = 3,
    max_merges: int = 5,
) -> Action:
    """The one thing to do next with a loop pull request, in the order a round takes them."""

    if pr.get("state") != "OPEN":
        return Action("closed", str(pr.get("state") or "unknown").lower())
    if record.get("parked"):
        return Action("wait", f"parked: {record['parked']}")
    # A push would take it out of the merge queue and restart every build queued behind it.
    if pr.get("in_merge_queue"):
        return Action("wait", "in the merge queue")
    handled = set(record.get("handled") or [])  # type: ignore[arg-type]
    # The review bot's comments are its review, even when its account is a user's.
    people = human_comments(pr, handled=handled, bots=[*bots, *([review_bot.removesuffix("[bot]")] if review_bot else [])])
    if people:
        # A person's request is answered even when the repair budget is spent.
        return Action("human", f"{len(people)} comment(s) from people", people)
    repairs, merges = int(record.get("repairs") or 0), int(record.get("merges") or 0)
    head = pr.get("head")
    if pr.get("mergeable") == "CONFLICTING":
        if f"merge:{head}" in handled:
            return Action("wait", "merging the base branch into this head already failed; it needs a person")
        if merges >= max_merges:
            return Action("park", f"it still conflicts with the base branch after {merges} merges")
        return Action("merge-base", "conflicts with the base branch")
    verdict = review_verdict(pr, bot=review_bot, markers=review_markers, commit=str(head))
    if verdict and verdict.get("state") == "CHANGES_REQUESTED" and verdict.get("id") not in handled:
        if repairs >= max_repairs:
            return Action("park", f"{review_bot} still requests changes after {repairs} repair rounds")
        return Action("fix-review", f"{review_bot} requested changes", verdict)
    # Checks of another commit say nothing about the head: no repair, and no head recorded as handled, on them.
    if pr.get("checks_commit") and pr.get("checks_commit") != head:
        return Action("wait", "the checks GitHub returned are for another commit than the head")
    # Only the checks that count are repaired or waited for: advisory ones are reported, never repaired. The review
    # bot's own checks are never repaired (its verdict stands for them) but must pass to merge.
    advisory = advisory_checks(pr, required, review_checks)
    repairable = summarize_checks(pr, required=required, ignore=[*review_checks, *advisory])
    # A failure on the base branch is a check name, or (name, app id) for the producer that reported it there.
    red_on_base = set(base_failures)
    failing = [label for label, key in zip(repairable.failed, repairable.failed_keys)
               if key[1] not in red_on_base and (key[1], key[2]) not in red_on_base]
    if failing and f"ci:{head}" not in handled:
        if repairs >= max_repairs:
            return Action("park", f"checks still fail after {repairs} repair rounds: {', '.join(failing)}")
        return Action("fix-ci", "failed checks: " + ", ".join(failing), failing)
    ready, why = merge_ready(pr, summarize_checks(pr, required=required, ignore=advisory), verdict,
                             review_bot=review_bot)
    failed_advisory = summarize_checks(pr, ignore=set(latest_checks(pr)) - set(advisory)).failed
    if failed_advisory:
        why += "; advisory checks failed: " + ", ".join(failed_advisory)
    return Action("ready" if ready else "wait", why)

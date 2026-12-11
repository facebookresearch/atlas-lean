"""The review job's decisions: which pull requests a worker may review, which code owners a change has, and the
text of what it posts.

These functions read the plain data :func:`.github.normalize_pr` returns, or a search result's, and decide
nothing about GitHub by themselves; the worker acts on their answers.
"""

from __future__ import annotations

import json
import re
from collections.abc import Iterable, Mapping, Sequence

from . import prstate
from .github import is_bot

CODEOWNERS_PATHS = (".github/CODEOWNERS", "CODEOWNERS", "docs/CODEOWNERS")
VERDICTS = {"approved": "APPROVE", "change requested": "REQUEST_CHANGES"}
_MAX_TEXT = 60000


def _login(author: object) -> str:
    return str((author or {}).get("login") or "").lower() if isinstance(author, Mapping) else str(author or "").lower()


def search_problem(node: Mapping[str, object], *, login: str, max_lines: int | None) -> str:
    """Why a search result is not worth a full read, or ``""``: a draft, this account's, too big, or with a review
    or a comment from anyone but its author and bots. The light read only covers ten comments: more rule it out."""

    author = node.get("author") or {}
    if node.get("isDraft"):
        return "a draft"
    if _login(author) == login.lower():
        return "this account opened it"
    if max_lines is not None:
        if node.get("additions") is None or node.get("deletions") is None:
            return "GitHub gave no size"
        if int(node["additions"]) + int(node["deletions"]) > max_lines:  # type: ignore[arg-type]
            return f"over {max_lines} changed lines"
    if int((node.get("reviews") or {}).get("totalCount") or 0) or int((node.get("reviewThreads") or {}).get("totalCount") or 0):  # type: ignore[union-attr]
        return "reviewed"
    comments = node.get("comments") or {}
    nodes = [item for item in comments.get("nodes") or [] if item]  # type: ignore[union-attr]
    if int(comments.get("totalCount") or 0) > len(nodes):  # type: ignore[union-attr]
        return "a long conversation"
    for item in nodes:
        who = item.get("author") or {}
        if not is_bot(who) and _login(who) != _login(author):
            return f"@{_login(who)} took part"
    return ""


def engaged(pr: Mapping[str, object]) -> str:
    """Who besides the author and bots reviewed or commented on ``pr``, or ``""``; a read that does not hold the
    whole conversation counts as engaged."""

    if not pr.get("conversation_complete"):
        return "the conversation is longer than one read returns"
    author = _login(pr.get("author"))
    for review in pr.get("reviews") or []:  # type: ignore[union-attr]
        if not is_bot({"login": review.get("author"), "__typename": review.get("author_type")}) \
                and _login(review.get("author")) != author:
            return f"@{review.get('author')} reviewed it"
    for comment in pr.get("comments") or []:  # type: ignore[union-attr]
        if not comment.get("bot") and _login(comment.get("author")) != author:
            return f"@{comment.get('author')} took part"
    return ""


def required_green(pr: Mapping[str, object], required: Iterable[str | tuple[str, int | None]] | None) -> bool:
    """Whether every check the base branch requires ran at the head and passed (a skipped one counts as passed),
    from the GitHub App the rule names if it names one; with no required check, whether every check passed."""

    if pr.get("checks_complete") is False or (pr.get("checks_commit") and pr.get("checks_commit") != pr.get("head")):
        return False
    latest = prstate.latest_checks(pr)

    def passed(check: Mapping[str, object]) -> bool:
        return check.get("status") == "COMPLETED" and check.get("conclusion") in prstate.OK

    wanted = [item if isinstance(item, tuple) else (item, None) for item in (required or ())]
    if not wanted:
        return bool(latest) and all(passed(check) for check in latest.values())
    for name, app in wanted:
        runs = [check for key, check in latest.items() if key[1] == name and (app is None or check.get("app") == app)]
        if not runs or not all(passed(check) for check in runs):
            return False
    return True


def lasting_problem(pr: Mapping[str, object], *, base: str, max_lines: int | None) -> str:
    """What keeps this head from review for good, unlike a draft, pending checks or a queue entry: it targets
    another branch, or changes more lines than the limit (or GitHub gives no size); ``""`` otherwise."""

    if str(pr.get("base") or "") != base:
        return f"it targets {pr.get('base')}, not {base}"
    if max_lines is not None:
        if pr.get("additions") is None or pr.get("deletions") is None:
            return "GitHub gives no size for it"
        lines = int(pr["additions"]) + int(pr["deletions"])  # type: ignore[arg-type]
        if lines > max_lines:
            return f"it changes {lines} lines, over the limit of {max_lines}"
    return ""


def pick_problem(pr: Mapping[str, object], *, login: str, base: str, max_lines: int | None,
                 required: Iterable[str | tuple[str, int | None]] | None, claimed: bool) -> str:
    """Why this account may not review ``pr``'s head now, or ``""``. A pull request it has not claimed must also
    be free: nobody but its author and bots has reviewed or commented on it."""

    if pr.get("state") not in (None, "", "OPEN"):
        return "closed"
    if pr.get("draft"):
        return "a draft"
    if _login(pr.get("author")) == login.lower():
        return "this account opened it"
    if pr.get("in_merge_queue"):
        return "in the merge queue"
    lasting = lasting_problem(pr, base=base, max_lines=max_lines)
    if lasting:
        return lasting
    if not claimed:
        taken = engaged(pr)
        if taken:
            return taken
    if not required_green(pr, required):
        return "its required checks have not all passed"
    return ""


def author_comments(pr: Mapping[str, object]) -> list[str]:
    """The ids of the pull request's author's comments and reviews, oldest first."""

    author = _login(pr.get("author"))
    return [str(comment.get("id")) for comment in pr.get("comments") or []  # type: ignore[union-attr]
            if _login(comment.get("author")) == author]


def parse_codeowners(text: str) -> list[tuple[re.Pattern[str], tuple[str, ...]]]:
    """CODEOWNERS rules in file order, as (path pattern, owners); the last rule that matches a path wins."""

    rules: list[tuple[re.Pattern[str], tuple[str, ...]]] = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        fields = line.split()
        owners: list[str] = []
        for field in fields[1:]:
            if field.startswith("#"):
                break
            owners.append(field)
        rules.append((path_pattern(fields[0].replace("\\ ", " ")), tuple(owners)))
    return rules


def path_pattern(text: str) -> re.Pattern[str]:
    """A CODEOWNERS (gitignore-style) path pattern as a regular expression over repository-relative paths."""

    anchored = text.startswith("/") or "/" in text.rstrip("/")
    directory = text.endswith("/")
    body = text.strip("/")
    out, index = "", 0
    while index < len(body):
        if body.startswith("**/", index):
            out, index = out + "(?:.*/)?", index + 3
        elif body.startswith("**", index):
            out, index = out + ".*", index + 2
        elif body[index] == "*":
            out, index = out + "[^/]*", index + 1
        elif body[index] == "?":
            out, index = out + "[^/]", index + 1
        else:
            out, index = out + re.escape(body[index]), index + 1
    return re.compile("^" + ("" if anchored else "(?:.*/)?") + out + ("/.*" if directory else "(?:/.*)?") + "$")


def owners_of(path: str, rules: Sequence[tuple[re.Pattern[str], tuple[str, ...]]]) -> tuple[str, ...]:
    owners: tuple[str, ...] = ()
    for pattern, names in rules:
        if pattern.match(path):
            owners = names
    return owners


def reserved(paths: Iterable[str], patterns: Iterable[str]) -> str:
    """The first of ``paths`` that one of the profile's ``skip_paths`` patterns matches, or ``""``."""

    compiled = [path_pattern(pattern) for pattern in patterns]
    return next((path for path in paths if any(pattern.match(path) for pattern in compiled)), "")


def parse_report(text: str) -> dict[str, object]:
    """The JSON object a review agent answers with, alone or as the last object of its answer; ``{}`` otherwise."""

    text = text.strip()
    fenced = re.findall(r"```(?:json)?\s*(\{.*?\})\s*```", text, re.DOTALL)
    for candidate in [text, *reversed(fenced), text[text.find("{"): text.rfind("}") + 1]]:
        try:
            data = json.loads(candidate)
        except ValueError:
            continue
        if isinstance(data, dict):
            return data
    return {}


def _mark(fields: Mapping[str, object]) -> str:
    return "<!-- autoform-work " + json.dumps(dict(fields), sort_keys=True, separators=(",", ":")) + " -->"


def _inert(text: object) -> str:
    """An agent's text with no HTML comment in it, so that the only marker of what the loop posts is its own."""

    return str(text).replace("<!--", "&lt;!--")


def review_body(text: str, *, verdict: str, login: str, agent: str, guide: str, base: str, head: str, site: str,
                to: str, code_owner: bool) -> str:
    """The posted review: the agent's findings, a line saying an agent wrote it, the loop's marker, and the
    verdict line last."""

    kept = [line for line in _inert(text).strip().splitlines() if not line.strip().lower().startswith("verdict:")]
    findings = "\n".join(kept).strip()[:_MAX_TEXT]
    note = (
        f"This review was written by an AI agent ({agent}) that `autoform work`, AutoformBot's worker loop, runs for "
        f"{login}. It reviewed head `{head}` against `{guide}` as `{base}` has it."
    )
    if code_owner:
        note += (f" {login} is a code owner of files this pull request changes, so the verdict is posted as a"
                 " comment and the decision stays with them.")
    mark = _mark({"review": verdict, "head": head, "site": site, "to": to})
    return f"{findings}\n\n---\n{note}\n{mark}\n\nVerdict: {verdict}\n"


def reply_body(text: str, *, login: str, agent: str, head: str, site: str, to: str) -> str:
    note = f"Written by an AI agent ({agent}) that AutoformBot's worker loop runs for {login}, reviewing this pull request."
    return f"{_inert(text).strip()[:_MAX_TEXT]}\n\n---\n{note}\n" + _mark({"review": "reply", "head": head, "site": site,
                                                                        "to": to}) + "\n"

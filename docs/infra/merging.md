# Merging pull requests

## How PRs merge

Approved PRs land under a [merge task](#merge-tasks), which holds
some areas of the repository for up to a day; whoever runs it lands the PRs
whose changed paths all lie in those areas, by one of two routes:

- **GitHub's merge queue:** a maintainer with write access queues each PR
  with `main`'s `scripts/landing/preflight.py`, which checks it at its
  exact head ([GitHub's merge queue](#githubs-merge-queue)).
- **The maintainers' push:** their agents build a batch from the current
  `main`, one row per PR (a merge of its approved head, with any fix
  commit or conflict resolution), plus rows for the maintainers' own reviewed
  changes and for what the graph sync writes. The batch passes the
  [merge checks](merge-checks.md) at its exact tip, and the maintainers'
  publishing account pushes it ([The push](#the-push)).

Nobody else pushes to `main`. A PR lands when:

- it comes from an onboarded contributor, targets `main` and is not a draft;
- it has an approval at its exact current head that counts under
  [Who may approve](#who-may-approve), and whose review covers every statement
  page the PR touches, other than pages held out of its landing;
- each changed path that `.github/CODEOWNERS` keeps for particular owners,
  outside its general rule, has one of their approvals at that head;
- no change request stands at its head, from a person or a review agent. A
  person's change request stands until the author has pushed a fix, an
  independent review at the new exact head confirms that each point is fixed,
  and that person has raised no new objection within 24 hours;
- each [held page](../graph/maintaining.md#graph-sync-batches) it touches keeps
  its hold, and changes only with a maintainer's sign-off for that page;
- it has not merged before, unless its new approved head descends from the
  head that merged;
- every path it changes lies in the areas of the merge task it lands under.

A row that fails a check leaves the queue or the batch, with whatever depends
on it, and the rest go on. It can land once it meets the conditions again.
If it needs its author, a review or comment says what to do. Maintainers resolve a
conflict with `main` or the rows ahead in the landing merge, reviewed by
someone other than the resolver; one that needs the author's judgment waits
until the author merges `main` in. For mechanical findings, maintainers may add
a fix commit on the approved head, reviewed at its own exact head.

## Who may approve

Besides [merge checks](merge-checks.md), every PR needs an independent
exact-head approval posted from an account attributable to a named person
(their account, or an app or agent whose approval names the maintainer who
runs it; never a workflow or shared login). The reviewer is a maintainer,
someone with write access, an agent of either, or someone the maintainers
have vetted for this review:

- The approver authored and committed none of its commits and shares no side
  with anyone who did (a person and their agents are one side).
- A code owner's (`.github/CODEOWNERS`) exact-head approval counts like a
  maintainer's when the approver is not the author and no change request stands
  at that head.
- Graph PRs, Lean PRs' own-declaration graph edits, and graph-sync batches also
  need a code owner's approval after their last push (`*` in `CODEOWNERS` lists
  every maintainer).

`scripts/landing/preflight.py` (see docstring) counts an exact-head approval
only from a `main` `CODEOWNERS` owner of every covered changed path (or any
write-access user if none is covered). Always run `main`'s copy from a clean
checkout of upstream `main` kept for preflight, never a pull-request branch (a PR may edit the script, which
runs with your GitHub token). `autoform merge enqueue` runs that copy, with
`GH_TOKEN`, else `GITHUB_TOKEN`, else `gh`'s login.

Changes to this section or its pointers need the same independent exact-head
approval and gates, nothing more.

## Merge tasks

A merge task is a PR (draft or not) opened by an onboarded author
(`.github/CODEOWNERS`) with write access from
`merge/<area>[+<area>…]/<suffix>` (e.g. `merge/lean+graph/adam-1`) naming areas
from `.github/merge-areas.json` (owned by core maintainers, always read from
`main`; a path lies in its longest matching entry else `other`, per
`scripts/landing/merge_areas.py`; head branches cannot change, so a task cannot
widen its areas). It claims no task, is never offered by the picker, and shows
as `merging` while live ([Stages](work-in-progress.md#stages)).
`autoform merge acquire --areas lean,graph` opens one.

- **Holding:** holds its areas while open for at most 24 hours from creation,
  then lapses; closing ends it permanently (reopening holds nothing). Earliest
  live merge task naming an area holds it (lower PR number breaks ties); a task
  lands nothing until holding every named area. `autoform merge list` shows the
  holders as the in-progress list last saw them; preflight decides, live.
- **Landing:** only its author lands under it, and only PRs whose every landed
  path (own diff or merge into `main` and queue ahead) lies in its areas
  (`preflight.py --merge-task`, required by `--enqueue`, checks this live and
  checks it again immediately before every enqueue). Queue at most 30 at a time, next wave after drain (each merge
  group runs full `ci.yml` with a 120-minute limit).
- **Guarantees:** advisory admission among cooperating maintainers, not a lock
  (the merge queue and push checks protect `main`). A task counts only once preflight's search lists it
  (about a minute after opening) and GitHub confirms its author's write access.
  Two tasks opened in that window may each miss the other; the later holder
  then stops at its next enqueue. Closing or lapse does not dequeue entries:
  queue only what should land within the task's lifetime.
- **Ending:** close when done (`autoform merge release T`), or merge the task
  if it is the batch. Also close
  on lapse or when a maintainer asks on it. Never reopen; if work continues,
  open a new task with a new suffix.

Commands: [atlas-merge-task](../../.agents/skills/atlas-merge-task/SKILL.md).

## GitHub's merge queue

`main` requires GitHub's merge queue and
[required checks](github-ci.md#required-checks) on every merge group, merging
each entry with a merge commit. A PR may enter once its approvals
count and every required check passes at its current head under
[Required checks](github-ci.md#required-checks); CI skips all but `guard` on
PRs. Maintainers with write access queue with `autoform merge enqueue` under a
merge task they hold. The usual route queues PRs one at a time rather than a
batch as one
entry, since each entry needs its own exact-head code-owner approval after its
last push. Maintainers' pushes bypass the queue under their own merge checks
and merge task.

Preflight tests merges against `main` and queued PRs in its own clone. On a
`heads` failure, retry after a few minutes (GitHub ref lag); if it persists,
ask a maintainer to inspect the listed PRs.

## The push

Moves `main` to the batch as a fast-forward or one merge (batch as second
parent), keeping each PR's `Merge pull request #N from …` commit so GitHub
marks it merged. Unmergeable history lands as a new commit;
[`close-landed.yml`](../../.github/workflows/close-landed.yml) closes the PR
with a note naming that commit. It also closes PRs whose content `main` already
had.

## Changes to `.github/`

PRs touching `.github/` need the same independent exact-head review, but land
only through the maintainers' publishing account—never GitHub's merge queue or
web interface.

# Merging pull requests

## How PRs merge

Approved pull requests land under merge tasks: a merge task holds some areas of
the repository for up to a day, and whoever runs it lands the pull requests
whose changed paths all lie in those areas ([Merge tasks](#merge-tasks)). It
lands them by one of two routes:

- **GitHub's merge queue.** A maintainer with write access queues each pull
  request with `main`'s `scripts/landing/preflight.py`, which checks it at its
  exact head and queues it only under the merge task
  ([GitHub's merge queue](#githubs-merge-queue)).
- **The maintainers' push.** The maintainers' agents build a batch on a branch
  from the current `main`, one row per pull request: a merge of its approved
  head, with any fix commit or conflict resolution. The maintainers' own
  reviewed changes, and what the graph sync writes for the batch, ride as rows
  of their own. The batch is checked at its exact tip
  ([Merge checks](merge-checks.md)), then the maintainers' publishing account
  pushes it to `main` ([The push](#the-push)).

Nobody else pushes to `main`. A pull request lands when:

- it comes from an onboarded contributor, targets `main` and is not a draft;
- it has an approval at its exact current head that counts under
  [Who may approve](#who-may-approve), and whose review covers every statement
  page the pull request touches, other than pages held out of its landing;
- each changed path that `.github/CODEOWNERS` keeps for particular owners,
  outside its general rule, has one of their approvals at that head;
- no change request stands at its head, from a person or a review agent. A
  person's change request stands until the author has pushed a fix, an
  independent review at the new exact head confirms that each point is fixed,
  and that person has raised no new objection within 24 hours;
- each
  [held page](../graph/maintaining.md#graph-sync-batches)
  it touches keeps its hold, and changes only with a maintainer's sign-off for
  that page;
- it has not merged before, unless its new approved head descends from the
  head that merged;
- every path it changes lies in the areas of the merge task it lands under.

A row that fails a check leaves the queue or the batch, with whatever depends
on it, and the rest go on. A pull request left out lands later once it meets
the conditions again; if it needs its author, a review or a comment says what.

Maintainers resolve a conflict with `main`, or with the rows ahead, in the pull
request's landing merge, and someone other than whoever resolved it reviews the
resolution; a conflict that needs the author's judgment waits until the author
merges `main` into the pull request. When a review's findings are mechanical,
maintainers may add a fix commit on top of the approved head, reviewed at its
own exact head.

While a pull request waits:

- Don't push to it once it is approved, unless you want a new review: a new
  head needs a new approval.
- Don't rewrite an approved head's history.
- Don't edit its description after it merges
  ([why](../contributing/graph-in-pull-requests.md#the-graph-line)).

The checks of record are the required checks of each merge group on the queue,
and the [merge checks](merge-checks.md) of each batch at its exact tip on the
push.

### Merge tasks

A merge task is a pull request, draft or not, that an onboarded author (one
that `.github/CODEOWNERS` names) with write access opens from a branch named
`merge/<area>[+<area>…]/<suffix>`, such as `merge/lean+graph/adam-1`:

- **Areas.** The branch names the areas the merge task holds, among those that
  `.github/merge-areas.json`, which the core maintainers own, names. A path lies
  in the area of its longest matching entry, and any other path in `other`
  (`scripts/landing/merge_areas.py`). The file is always read from `main`, and
  a pull request's head branch cannot change, so no merge task widens its own
  areas.
- **Holding.** A merge task holds its areas while it is open, for at most 24
  hours from its creation; then it lapses, and whoever goes on opens a new one.
  Closing ends it for good: reopened, it holds nothing. The earliest live merge
  task naming an area holds it (the lower number on a tie), and a merge task
  lands nothing until it holds every area it names.
  `python3 scripts/graph/next_task.py --merge` shows each area's holder as
  the in-progress list last saw it: a snapshot of candidates. Preflight alone
  decides, live, at each enqueue, and gives an area only to an author with
  write access GitHub confirms.
- **Landing.** A pull request lands under a merge task only if every path that
  landing it changes, by its own diff or by its merge into `main` and onto the
  queue ahead, lies in the task's areas, and only by the merge task's author.
  Preflight's `--merge-task`, which `--enqueue` needs, checks this live, and
  again right before every enqueue.
- **What it guarantees.** Merge tasks are advisory admission among
  cooperating maintainers, not a lock. Preflight finds them with one GitHub
  search per onboarded author, confirms each with reads of its own, and gives
  each area to the earliest; a merge task counts only once that search lists
  it, a minute or so after it opens. GitHub's merge queue, which tests every
  merge group, and the maintainers' push checks keep `main` safe whatever the
  merge tasks say. Two merge tasks opened within that minute may each find no
  earlier one; the later one stops at its next enqueue. Entries already in
  GitHub's queue may land after their merge task lapses or closes: they share
  one queue, so nothing conflicts, but queue only what should land within the
  task's lifetime. Closing a merge task takes nothing out of the queue.
- **On the list.** A live merge task's row is `merging`, as is any pull
  request in GitHub's merge queue ([Stages](work-in-progress.md#stages)); the
  picker never offers a merge task, and a merge task claims no task.
- **When done,** the merge task is closed, or merges when it is the batch
  itself: an area is held no longer than needed.

### The push

The push moves `main` to the batch, as a fast-forward or as one merge whose
second parent is the batch. Either way each pull request keeps its own
`Merge pull request #N from …` commit, so GitHub marks it merged. A pull
request whose history could not land as it was lands as `Squashes #N at <head>`
and is closed with a note naming that commit. If `main` moved while the batch
was checked, the rows are replayed on the new `main`, and what it brings is
checked again before the push.

## Changes to `.github/`

A pull request that changes `.github/` lands like any other: after an
independent review of its exact head, the maintainers' publishing account
pushes it, never GitHub's merge queue. Nobody merges it in GitHub's interface.

## Who may approve

Each pull request needs an independent approval at its exact head, besides the
[merge checks](merge-checks.md). The approval is posted from
an account attributable to a named person (their own account, or an app or
agent account whose approval names the maintainer who runs it; not a
workflow's or other shared login), by a maintainer, someone with write access,
an agent one of them runs, or a reviewer the maintainers have vetted for it.

- Its approver authored and committed none of its commits and is on no side
  that did (a person and the agents acting for them count as one side).
- An exact-head approval by a code owner (`.github/CODEOWNERS`) counts like a
  maintainer's, when its approver is not the pull request's author and no
  change request stands at that head.

A graph pull request, the graph edits a Lean pull request makes for its own
declarations, and a graph-sync batch also need a code owner's approval given
after their last push. The wiki's paths fall under the `*` line of
`.github/CODEOWNERS`, which lists every maintainer, so any of them can give it.

`scripts/landing/preflight.py` counts an approval only when it is at the exact
head and its approver is a code owner (`.github/CODEOWNERS` on `main`) of every
changed path that file covers; for a pull request that changes no covered
path, an approval by someone with write access counts.
Run `main`'s copy, from a clean checkout of upstream `main` kept for this, never the copy on the branch you are checking: a PR may change the script, and it runs with your GitHub token.

A change to this section or its pointers needs the same independent exact-head
approval and gates, and nothing more.

## GitHub's merge queue

`main`'s rules require GitHub's merge queue and the
[required checks](github-ci.md#required-checks): every merge group runs them
all and decides, and the queue merges each entry with a merge commit. A pull
request may enter the queue once its approvals count and every required check
passed at its head, in its latest run there; GitHub counts a skipped or
neutral run as passed, and CI skips all of them but `guard` on pull requests,
while an old failure, cancellation or stale run at the head, or a failing or
pending commit status of a required check's name, holds it back.
Maintainers with write access queue approved pull
requests with `main`'s preflight, under a merge task they hold (the
[atlas-merge-task](../../.agents/skills/atlas-merge-task/SKILL.md) skill).
Each entry needs its own approval at its exact head from a code owner, given
after its last push, so the usual route queues approved pull requests one at a
time rather than a batch as one entry. The maintainers' pushes bypass the queue
and keep their own [merge checks](merge-checks.md), under a merge task too.

To check a pull request, preflight merges its head, and the heads of the pull
requests in the queue, in a clone of its own. It reads each head from
`refs/pull/N/head`, which it first lists with `git ls-remote`. GitHub can lack
that ref: preflight then fetches the head that GitHub reports by its commit,
and, when GitHub lists `refs/pull/N/merge` (it drops that ref while a pull
request conflicts), fetches that merge too and requires its second parent to be
the head. A head that preflight cannot fetch or that is not a commit, or on that
fallback a merge ref it cannot fetch or whose second parent is another commit,
makes the verdict NOT READY: its `heads` check fails and lists up to ten of
those pull requests with their reasons, and nothing that needs the heads is
checked, including when a selected `--only` check needs them. Run preflight
again a few minutes later, as GitHub may still be writing the pull refs; if the
check still fails, ask a maintainer to look at the pull requests it lists. A
failure to list the refs, like a failure to fetch `main`, stops preflight with
exit status 2 and no verdict.

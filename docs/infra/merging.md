# Merging pull requests

## How PRs merge

The maintainers land approved pull requests in batches. Nobody else pushes to
`main`, and nothing lands through GitHub's merge queue.

The maintainers' agents build each batch on a branch from the current `main`,
one row per pull request: a merge of its approved head, with any fix commit or
conflict resolution. The maintainers' own reviewed changes, and what the graph
sync writes for the batch, ride as rows of their own. The batch is checked at
its exact tip ([Merge checks](merge-checks.md)), then the maintainers'
publishing account pushes it to `main` ([The push](#the-push)).

A pull request joins a batch when:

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
  head that merged.

A row that fails a check leaves the batch, with whatever depends on it, and the
rest go on. A pull request left out joins a later batch once it meets the
conditions again; if it needs its author, a review or a comment says what.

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

The checks of record run off GitHub, on each batch at its exact tip:
[Merge checks](merge-checks.md).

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
pushes it. Nobody merges it in GitHub's interface.

## Who may approve

Each pull request needs an independent approval at its exact head, besides the
[merge checks](merge-checks.md). The approval is posted from
an account attributable to a named person (their own account, or an app or
agent account whose approval names the maintainer who runs it; not a
workflow's or other shared login), by a maintainer, someone with write access,
an agent one of them runs, or a reviewer the maintainers have vetted for it.

- Its approver authored and committed none of its commits and is on no side
  that did (a person and the agents acting for them count as one side).
- An exact-head approval by akiezun, Deicyde, CharlesArnal, rammalahmad or
  zibo-yang counts like a maintainer's, when its approver is not the pull
  request's author and no change request stands at that head.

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

## GitHub's merge queue (not used today)

`main`'s rules still require GitHub's merge queue and the
[required checks](github-ci.md#required-checks). The maintainers' pushes bypass
them; they stay as a backstop for anything merged on GitHub, which is why the
required workflows keep their `merge_group` triggers.

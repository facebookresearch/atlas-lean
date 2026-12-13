# Merging pull requests

## How PRs merge

Maintainers merge approved pull requests in batches, about every one to two
hours when there is enough to merge. Do not push to `main` yourself, and do not
rely on GitHub's merge queue or auto-merge.

A pull request joins a batch when:

- it comes from an onboarded contributor and is not a draft;
- it has a GitHub approval at its exact current head from someone other than
  its author that counts under [Who may approve](#who-may-approve);
- each file whose code owner must be a maintainer (workflows, files that the
  required checks read, the Mathlib-moves ledger in `scripts/mathlib-moves.d/`)
  has that code owner's approval;
- no person's change request stands at its head.

[Who may approve](#who-may-approve) says which approval each pull request
needs.

Maintainers resolve mechanical conflicts in the batch; otherwise the pull
request waits until its author merges `main` into it. When a review's findings
are mechanical, maintainers may add their own fix commits on top, listed in a
comment on the pull request. The GitHub workflows' results help, but the gate
is the checks on the combined batch.

### Checks on the batch

Before a batch is pushed, the maintainers' tools check the combined tree:

- a full build of the libraries and their tests, from a clean checkout;
- an axiom audit (only `propext`, `Classical.choice` and `Quot.sound`, and no
  `sorry` or other escape hatch) and a scan for forbidden constructs;
- an import check: no dangling imports, and the libraries' layering kept (for
  example, `MathlibExt` imports neither CSLib nor Physlib);
- the graph and page checks: pages match the generator, link rows name
  existing declarations, the maths renders, placements and the taxonomy hold,
  and no page is duplicated;
- `scripts/test_scripts.sh` and the preflight checks;
- AutoformBot's own lint and tests, when the batch changes `autoform/`;
- that the merge history lists exactly the batch's pull requests, and that
  nothing collides with an open graph-sync batch.

A finding drops that pull request, and whatever depends on it, from the batch;
it never blocks the rest. A dropped pull request is tried again in a later
batch once fixed; if it needs its author, a review or a comment says what.

### The push

A batch is a branch made from the current `main`. Each pull request is merged
at its approved head ("Merge pull request #N …"), followed by any fix commits.
A last merge commit has the old `main` as first parent and the batch as second,
so `main`'s first-parent history has one commit per batch, and `main` moves
only if nobody pushed in between. GitHub then marks each pull request merged,
since its head is in `main`. A pull request whose head moved after the batch
was cut is closed, with a note naming the head that merged.

While a pull request waits:

- Don't push to it once it is approved, unless you want a new review: the
  batch takes the approved head, not later commits.
- Don't rewrite an approved head's history.
- Don't edit its description after it merges
  ([why](../contributing/graph-in-pull-requests.md#the-graph-line)).

A graph-sync batch lands through its own pull request once a code owner has
reviewed it; if `main` has moved by then, it lands as a merge onto the current
`main`, with the checks run again.

## Changes to `.github/`

The batches cannot change workflow files. A pull request that touches
`.github/` merges on GitHub instead: a code owner other than its author
approves its exact head, the [required checks](checks.md#required-checks)
pass, and a maintainer merges it. Tell the maintainers first, so that their
next batch lands around it.

## Who may approve

Each pull request needs an independent approval at its exact head (for
example, Charles Arnal's agent or the maintainers' review agents) plus the
maintainers' own quality and security gates (the
[checks on the batch](#checks-on-the-batch) and the
[required checks](checks.md#required-checks)), besides every other approval
[CONTRIBUTING.md](../../CONTRIBUTING.md) requires. The approval is posted from
an account attributable to a named person (their own account, or an app or
agent account whose approval names the maintainer who runs it; not a
workflow's or other shared login), by a maintainer, someone with write access,
an agent one of them runs, or a reviewer the maintainers have vetted for it.
An approval counts for the merge queue when it is at the exact head and its
approver is a code owner (CODEOWNERS at the PR's base) of every changed path
that CODEOWNERS covers; for a pull request that changes no covered path, an
approval by someone with write access to the repository counts.

- Its approver authored and committed none of its commits and is on no side
  that did (a person and the agents acting for them count as one side).

A change to this section or its pointers needs the same independent exact-head
approval and gates, and nothing more.

## GitHub's merge queue (not used today)

`main`'s rules still configure GitHub's merge queue, but nothing lands through
it today. It tests each entry on top of `main` and the entries ahead of it, and
lands it only if the required checks pass on that tree. If it is used again,
follow the [atlas-merge-queue](../../.agents/skills/atlas-merge-queue/SKILL.md)
skill.
`.github/workflows/auto-merge.yml` serves it.

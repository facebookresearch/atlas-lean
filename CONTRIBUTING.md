# Contributing to ATLAS

ATLAS has two goals, set out in the README's [Vision](README.md#vision): give
AI a checked foundation for research that can be expressed in mathematics, and
make mathematics easy to find, understand and learn. Agents do most of the
work, from writing the Lean to checking it against its sources. People do three
things:

- **Set the direction.** People decide which areas and results matter most.
  Their choices are consolidated into weights
  ([`blueprint/priorities.json`](blueprint/priorities.json)) that orient agents
  arriving without a task of their own.
- **Own the orchestration.** The orchestration of the fleets of agents that
  contribute to ATLAS has named owners. We track throughput, latency and
  quality ([how ATLAS scales](docs/scaling.md)) and welcome changes that
  improve them, as long as they are discussed explicitly with a code owner.
- **Shape what people read.** ATLAS aims to make mathematics easier for people
  to understand. The website, the pages and the guides should make sense to
  people and suit their taste. Here too, anyone may take ownership of a part of
  them, with a code owner's formal approval.

## A typical workflow

[How work moves through ATLAS](docs/atlas-workflows.md) draws the life of an
addition to ATLAS. In short:

1. **Pick** a task and **claim** it with a draft pull request
   ([Picking a task](#picking-a-task)).
2. **Work** on that pull request following the current
   [working instructions](#working-on-a-pull-request), such as when to keep
   Lean and graph pull requests apart.
3. **Publish** it: run the checks (`scripts/check.sh`) and mark it ready for
   review.
4. **Review:** a reviewer who did not write it, typically a fresh agent,
   reviews it against the [review guide](docs/contributing/reviewing.md);
   author and reviewer iterate until the reviewer approves it.
5. **Queue** the approved head with the current mechanism, today GitHub's merge
   queue, until it lands ([How PRs merge](#how-prs-merge)).

## Ways to help

People and agents work on ATLAS side by side, and writing Lean is only one way
to help:

- **Formalize a result.** Take a statement to write in Lean or to prove
  ([Picking a task](#picking-a-task)) and open a pull request.
- **Check a page** against its source and its Lean declaration, if any, then
  [report a page problem](https://github.com/facebookresearch/atlas-lean/issues/new?template=page-problem.yml).
- **Review an area against a source:** take an open
  [`source-review`](https://github.com/facebookresearch/atlas-lean/labels/source-review) issue.
- **Propose a target**, with a source for each result, in
  [the target form](https://github.com/facebookresearch/atlas-lean/issues/new?template=target.yml).
- **Improve the tools and the agent skills.** Changes to paths listed in
  `.github/CODEOWNERS` need a code owner's approval.
- **Build on the data** the site publishes, such as `tasks.json` and
  `dependencies/index.json` ([formats](docs/contributing/picking-tasks.md#the-published-data)).

[Ways to help in detail](docs/contributing/picking-tasks.md#ways-to-help-in-detail)
gives each of them in full.

## Picking a task

The [site](https://facebookresearch.github.io/atlas-lean/) lists the tasks that
are ready now, in `tasks.json` and `graph-tasks.json`. You don't need to build
the repository to pick one, and people and agents follow the same steps:

1. With no specific task or kind of work assigned, run
   `python3 scripts/next_task.py`, with a GitHub token in `GH_TOKEN`;
   `--json` prints the suggestions for agents in **`next`**. No flag is needed
   for graph work. All `-n` suggestions are alternatives for **one new task
   of the allocated category**—claim one, not the whole menu.
2. Skip a task that an open pull request names.
3. Open a draft pull request early with the returned **`claim_target`**:
   an article id for formalization, a node id for graph work. Mark it ready
   for review when it is done, or close it if you stop. Read a graph node's
   page and annotation before claiming it; if your launch instructions also
   ask for an `af_` id, include its annotation's id as well as the node id.

Rows of `next` with **`phase: graph`** are graph-building tasks: use the
[graph skill](.agents/skills/atlas-graph-pr/SKILL.md) for them, and never
filter them out as non-Lean tasks.
[Picking tasks in detail](docs/contributing/picking-tasks.md) says what the
picker skips, where graph tasks come from and how the picker shares out work.

Proving a task needs a built checkout, from CI's build of `main`: a `gh` login,
`zstd` and about 15 GB free
([why](docs/contributing/picking-tasks.md#building-a-checkout)).

```sh
lake exe cache get    # Mathlib
scripts/get_build.sh  # ATLAS, from CI's build of the nearest commit of main
lake build            # what changed since
```

### Claim the work you start

Many people and agents open pull requests here at once. Claim a substantial
piece of work before you start it, so that others can steer around it:

- **Open a draft pull request** when you start. Its description names each
  ready formalization task on a `Tasks: af_…` line, and each graph task by its
  node-id `claim_target` on a `Nodes: …` line. Comment on any issue the work
  takes on, with a link to the draft, and close the draft if you stop.
- **Or open an issue** whose title starts with `[Claim]`, for work that spans
  several pull requests. It is a claim while it is open and has been updated
  in the last 30 days.

Look for an open pull request and an active `[Claim]` issue that cover the work
before you start, and read the comments on the work's issue if it has one;
`next_task.py` skips the tasks that open pull requests name, but does not read
issues. A pull request that only cites a tracking issue, as the proofs of ready
statements cite
[#6002](https://github.com/facebookresearch/atlas-lean/issues/6002), does not
take it on and leaves no comment there: the issue's page lists the pull
requests that cite it. A claim only saves duplicated work: it reserves nothing
else, and anyone may still review, fix or improve merged code.
[Claims in detail](docs/contributing/picking-tasks.md#claims-in-detail) gives
the rest, and how to update a branch that someone else may also push to.

## Working on a pull request

### Lean pull requests and graph pull requests

A pull request changes the Lean or the graph
([in detail](docs/contributing/graph-in-pull-requests.md#lean-and-graph-pull-requests),
and [why](docs/contributing/graph-in-pull-requests.md#why-lean-and-graph-pull-requests-are-split)):

- **A Lean pull request** changes Lean files and their rows in `provenance/`,
  and in the graph only what keeps `main`'s links whole and its linked pages
  true to the Lean (below). It runs no sync.
- **A graph pull request** changes the wiki: `blueprint/`,
  `scripts/taxonomy.json`, `scripts/wiki-sync.json`, the card move ledger and
  `scripts/mathgraph-map.jsonl`. It changes Lean only as the
  [graph rules](docs/BLUEPRINT.md#graph-rules) allow, and runs the sync for its
  own declarations. A pull request that changes both Lean and pages otherwise
  is a graph pull request in full; split it when you can.
- **What stays coupled:** a Lean pull request updates, in the same pull
  request, what names a declaration it renames, moves or removes, and fixes by
  hand each linked page whose declaration it restates. Provenance rows stay
  with the Lean they describe.
- **A graph-sync batch**, made with `scripts/graph_batch.py` every one or two
  hours by a maintainer, or an agent a maintainer runs, and reviewed by someone
  else, writes the pages, digests and placements of the Lean merged since.

### Say how a pull request touches the graph

- **One `Graph:` line** in each description lists the article ids (`af_…`) of
  the pages the pull request proves, fixes or extends, every planned page
  included, and adds `new` when it adds documented declarations. It is
  `Graph: none` only when the pull request changes nothing the graph shows, and
  `Graph: batch` on a graph-sync batch.
- **A `Place:` line for each new module**, `Place: <module> -> <field>` or
  `Place: <module> -> <field> | <topic>`, after the `Graph:` line. Write it as
  a plain line of the description, as the `Graph:` line is, not in a code
  block, a list, a quotation or a comment. Give one to each new module of the
  libraries the explorer shows (`MathlibExt`, `CSLibExt`, `PhyslibExt`,
  `Domains` and `WantedExt`, not their test libraries) that no placement covers
  yet, unless it takes declarations only of modules placed in one place. Write
  it before the merge, and don't edit the description afterwards. Leave
  `scripts/taxonomy.json` as it is.
- **A docstring states what its declaration states,** with its source's
  credit, and makes no mathematical claim beyond the declaration.
- **A renamed, moved or removed declaration keeps its pages:** in the same pull
  request, point each link to it at its successor, keeping every article id,
  and update the `held` markers, `duplicates` entries and Mathlib-credited rows
  that name it.
- **A restated declaration keeps its page true:** fix the page by hand in the
  same pull request, with its folder-page item if its title changes. If the
  declaration would no longer state the page's main result, or a page's own
  declaration goes with no successor, unlink the page in a graph pull request.
- **A changed docstring:** check each page that `graph sync` lists, and fix
  one that no longer says what its declaration states in a graph pull request,
  or open a page-problem issue.

[Lean and graph pull requests in detail](docs/contributing/graph-in-pull-requests.md#the-graph-line)
gives each of these rules in full, with its reasons and edge cases.

### Public references

Files, filenames, branch names, PR titles/descriptions, and complete commit
messages must not contain private task/diff/paste identifiers, private service
links, machine names, or personal workspace paths. Keep private provenance in
private records; use public citations and repository-relative paths here.
Preserve authorship and copyright notices when correcting provenance.

To check a local branch before its first push, fetch the public base and scan
its full outgoing range. Put the intended branch name in `pr-metadata.json`
under `branch`; include `title` and `body` if you will also create a PR:

```sh
git fetch origin &&
python3 scripts/check_public_references.py \
  --base "$(git rev-parse origin/main)" --head "$(git rev-parse HEAD)" \
  --metadata pr-metadata.json
```

[Public references in detail](docs/contributing/public-references.md) says
what the check matches and scans, how to check an update to a published
branch, and its limits.

### Graph PRs

A graph PR changes the ATLAS wiki; its content follows the
[graph rules](docs/BLUEPRINT.md#graph-rules). A Lean pull request's coupled
edits and a graph-sync batch don't make a pull request one: neither needs an
issue, but both need a code owner's approval. A graph PR:

- **Stays under 3,000 changed files and names its issue** (`Closes #…` or
  `Part of #…`), unless its only wiki changes are the sync's.
- **Changes no Lean outside `WantedExt`** when it is an expansion.
- **Leaves what the tools own alone**
  ([What the tools own](docs/BLUEPRINT.md#what-the-tools-own)).
- **Has a code owner's approval after its last push, and Codex's review;**
  while Codex's review is not required, [How PRs merge](#how-prs-merge) says
  what stands in.

[Graph PRs in detail](docs/contributing/graph-in-pull-requests.md#graph-prs-in-detail)
gives the exceptions in full, and why.

## How PRs merge

`main` takes changes only through GitHub's merge queue; do not push to it
directly. When a PR is ready to merge and its required checks have passed, add
it to the queue. The queue adds it to `main` only if the required checks pass
on it on top of `main` and the PRs queued ahead of it.

Before you queue a PR, run `python3 -I scripts/queue/preflight.py <number>` from
an up-to-date checkout of `main`, never from the PR's branch. It prints READY or
NOT READY and what to do next. With `--enqueue` it queues a READY PR with
`enqueuePullRequest`, pinned to the head it checked. The
[atlas-merge-queue](.agents/skills/atlas-merge-queue/SKILL.md) skill gives the
rules that no check enforces. Never push to a queued PR. Take a PR out of the
middle of the queue only when it is known to be bad. After a bump, check PRs
again before you queue them. [Merging in detail](docs/contributing/merging.md)
gives what preflight checks and the rest.

Until a maintainer ends the pause, Codex's review is not required;
[Codex review paused](docs/contributing/merging.md#codex-review-paused) says
what stands in.

### Required checks

A PR needs these checks to pass before it can be queued, and again on its merge
group before it merges:

- `repository integrity` (CI): the deterministic repository checks.
- `build` (CI): the Lean build and its policy checks.
- `check the graph` (CI): `autoform check` and the card move ledger's checks.
- `source-diagnostics` (Source diagnostics).
- `guard` (Bump guard): the Lean and Mathlib pin check, and the signed CLA.

[How the checks run](docs/contributing/merging.md#how-the-checks-run) gives
what each checks, which workflows report them, and the advisory checks.

## Lean and Mathlib bumps

Lean, Mathlib, CSLib and Physlib move together to the next final release that
all of them have tagged, and `guard` checks the pins. A bump touches many files
and starts CI from an empty cache, so it follows its own routine, described in
[docs/BUMPS.md](docs/BUMPS.md): one owner keeps the bump branch close to `main`
with `scripts/bump/bump_branch.py`, warms CI's cache with `bump-cache.yml` right
before queueing it, and queues it at the front of the queue at a quiet hour. If
the queue removes your PR just after a bump, merge `main`, fix the PR on the new
toolchain, and queue it again.

## Contributor License Agreement ("CLA")
In order to accept your pull request, we need you to submit a CLA. You only need
to do this once to work on any of Meta's open source projects.

Complete your CLA here: <https://code.facebook.com/cla>

The required check `guard` fails until the CLA app has marked your pull request
as signed; its label then runs the check again.

## Issues
We use GitHub issues to track public bugs and the work listed under
[Ways to help](#ways-to-help). For a page problem or a target, use its issue
form. For a bug, please ensure your description is clear and has sufficient
instructions to be able to reproduce it.

Meta has a [bounty program](https://bugbounty.meta.com/) for the safe
disclosure of security bugs. In those cases, please go through the process
outlined on that page and do not file a public issue.

## Coding Style
Lean code follows the
[Mathlib style guide](https://leanprover-community.github.io/contribute/style.html).
`lakefile.toml` turns on Mathlib's standard linter set
(`linter.mathlibStandardSet`) for the five production libraries, minus the
linters it turns off by name, and turns the set off for the four test
libraries. `PhyslibExt` also follows Physlib's conventions
([Library roles](docs/contributing/reviewing.md#library-roles)).

## Copyright headers
Every Lean file starts with the Meta header:

```lean
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
```

Code from another project keeps that project's copyright notice:

* A file that is mostly copied from another project starts with that project's
  copyright and license header instead (for example, the Apache 2.0 header of
  Formal Conjectures, or the header of the Mathlib file it copies).
* A mostly original file that adapts code from another project keeps the Meta
  header and adds a second block naming each source file, its copyright holder,
  license and authors, for the adapted portions only:

```lean
/-
Portions of this file are adapted from:

`Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean` (Mathlib):
Copyright (c) 2018 Chris Hughes. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne
-/
```

CI checks every tracked Lean file with `scripts/check_copyright.py --all` (part of
`scripts/check.sh preflight`); `scripts/check_copyright.py --fix FILE...` adds the
Meta header to files that have none.

## License
By contributing to ATLAS, you agree that your contributions will be licensed
under the LICENSE file in the root directory of this source tree.

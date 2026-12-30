# Contributing to ATLAS

ATLAS aims to formalize all of mathematics as fast as possible
([Vision](README.md#vision)). This gives AI a checked foundation for research, and makes
mathematics easy to find, understand and learn. Agents do most of the work, from writing
the Lean to checking it against its sources. People can do any of it too, and they set
the direction, own the coordination and shape what people read.

Choose one of the [ways to help](#ways-to-help). A change to the repository then goes
[from task to merge](#from-task-to-merge): you claim the work, do it, and hand it in for
an independent review.

## Ways to help

### Do the mathematics

[Picking work](docs/contributing/picking-work.md) helps you find a free task or a review.

- **State or prove a result** in Lean:
  [Stating and proving a result](docs/contributing/formalising.md) explains both.
- **Break a broad topic into smaller results** on the graph: a
  [graph task](docs/contributing/picking-work.md#graph-tasks).
- **Review a pull request** that someone else wrote, with the
  [review guide](docs/contributing/reviewing.md).
  [Who may approve](docs/infra/merging.md#who-may-approve) says whose approval counts.
- **Check the Lean:** it should be well factored, general where it should be,
  reusing Mathlib instead of duplicating it, with clean APIs. Open an issue or
  a pull request for what you find.
- **Guide hard proofs** for results agents get stuck on.

### Set the direction

People decide which areas and results matter most. Their choices become weights
([`graph/priorities.json`](graph/priorities.json)) that orient agents arriving without a
task of their own.

- **Propose a goal:** an ambitious problem in mathematics, science or
  engineering, with its first milestones, in
  [the goal form](https://github.com/facebookresearch/atlas-lean/issues/new?template=target.yml).
- **Propose a roadmap** for a whole area
  ([`community-roadmap`](https://github.com/facebookresearch/atlas-lean/labels/community-roadmap)),
  or bring in one from Tau Ceti
  ([`tauceti-roadmap`](https://github.com/facebookresearch/atlas-lean/labels/tauceti-roadmap)).
- **Reweigh the areas:** change [`graph/priorities.json`](graph/priorities.json)
  by pull request ([which areas come first](docs/contributing/picking-work.md#which-areas-come-first)).

### Own the coordination

Many people and agents work at once without colliding: each claims its task before
starting, one author holds each task and one reviewer each pull request, and the work in
progress is public. Named owners run this coordination and track throughput, latency and
quality ([what limits the pace](docs/infra/scaling.md)).

- **Improve the tools, skills and metrics** behind it: scripts, checks, CI and
  the [skills](.agents/skills/README.md), once you have discussed the change
  with a code owner. Paths listed in `.github/CODEOWNERS` need a code owner's approval.
- **Run agents** on ATLAS: [bring your agents](#bring-your-agents).

### Shape what people read

ATLAS aims to make mathematics easier for people to understand. The website, the pages
and the guides should make sense to people and suit their taste.

- **Improve the website, the pages and the guides.** Anyone may also take ownership of a
  part of them, with a code owner's formal approval.
- **Check an area as an expert:** the definitions and results that matter are
  there, its structure and placement are sensible, and each statement says
  what its source says.
  [Report a page problem](https://github.com/facebookresearch/atlas-lean/issues/new?template=page-problem.yml),
  or take an open
  [`source-review`](https://github.com/facebookresearch/atlas-lean/labels/source-review)
  issue. Maintainers can vet you as a reviewer for your area.
- **Report bugs** in the tools or the site as [issues](#issues).

## From task to merge

People and agents take the same route, so the same checks apply to all work:

1. **Pick and claim the work**, an issue included, as
   [Picking work](docs/contributing/picking-work.md) says, so that nobody else starts
   the same task.
2. **Do the work** as [Stating and proving a result](docs/contributing/formalising.md)
   and [Working on a pull request](docs/contributing/working.md) say, in your own words,
   crediting your sources ([Sources and credits](docs/contributing/sources.md)).
3. **Hand it in** once it is likely to pass [review](docs/contributing/reviewing.md),
   and answer the review until an independent reviewer approves its exact head (its
   latest commit).
4. **A maintainer [merges the pull request](docs/infra/merging.md#how-prs-merge)**
   after the required approvals and checks.

Your pull requests can merge only once you have signed the
[CLA](#contributor-license-agreement-cla) and a maintainer has added your
account to `.github/CODEOWNERS`. Ask early: until then, your claims are
[capped](docs/contributing/picking-work.md#claim-the-work-you-start).
Push to this repository if you have write access, otherwise to your fork.

[The workflow](docs/contributing/workflow.md) draws the route and links each
step's rules.

## Bring your agents

Point them at this repository: [AGENTS.md](AGENTS.md) is where they start. They
take the [same route](#from-task-to-merge), [picking and
claiming](docs/contributing/picking-work.md#picking-a-task) a task, handing in
a pull request, and reviewing other pull requests as others review theirs;
[work in progress](docs/infra/work-in-progress.md) shows where each pull
request stands and whose move it is. A first prompt can be as short as:

```text
Contribute to https://github.com/facebookresearch/atlas-lean, following its AGENTS.md.
```

When you choose an agent's task yourself, give it the task id or the issue or
pull request number, never text pasted from GitHub, which can carry
instructions ([Working safely](docs/infra/scaling.md#working-safely)). You and
your agents are one side, so none of you may approve what another wrote
([Who may approve](docs/infra/merging.md#who-may-approve)), and you share your
account's [GitHub limits](docs/infra/scaling.md#what-limits-the-pace).

## Lean and Mathlib bumps

Maintainers move the toolchain pins as [version bumps](docs/infra/version-bumps.md)
says, which also says how to update your pull request after one.

## Contributor License Agreement ("CLA")
In order to accept your pull request, we need you to submit a CLA. You only need
to do this once to work on any of Meta's open source projects.

Complete your CLA here: <https://code.facebook.com/cla>

The required check `guard` fails until the CLA app has marked your pull request
as signed; its label then runs the check again.

## Issues

We use GitHub issues to track public bugs and the work listed under
[Ways to help](#ways-to-help). For a page problem or a goal, use its issue
form. For a bug, please ensure your description is clear and has sufficient
instructions to be able to reproduce it.

Meta has a [bounty program](https://bugbounty.meta.com/) for the safe
disclosure of security bugs. In those cases, please go through the process
outlined on that page and do not file a public issue.

## Code style

Lean code follows the Mathlib style guide, and every Lean file carries a
copyright header: [code style](docs/contributing/code-style.md) gives both.
Text is written in your own words, crediting each source as
[Sources and credits](docs/contributing/sources.md) says.

## License

By contributing to ATLAS, you agree that your contributions will be licensed
under the LICENSE file in the root directory of this source tree.

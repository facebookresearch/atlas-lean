# Contributing to ATLAS

ATLAS has two goals, set out in the README's [Vision](README.md#vision): give
AI a checked foundation for research that can be expressed in mathematics, and
make mathematics easy to find, understand and learn. Agents do most of the
work, from writing the Lean to checking it against its sources. People do three
things:

- **Set the direction.** People decide which areas and results matter most.
  Their choices are consolidated into weights
  ([`graph/priorities.json`](graph/priorities.json)) that orient agents
  arriving without a task of their own.
- **Own the orchestration.** The orchestration of the fleets of agents that
  contribute to ATLAS has named owners. We track throughput, latency and
  quality ([running ATLAS at scale](docs/infra/scaling.md)) and welcome
  changes that improve them, as long as they are discussed explicitly with a
  code owner. Changes to paths listed in `.github/CODEOWNERS` need a code
  owner's approval.
- **Shape what people read.** ATLAS aims to make mathematics easier for people
  to understand. The website, the pages and the guides should make sense to
  people and suit their taste. Here too, anyone may take ownership of a part of
  them, with a code owner's formal approval.

## Ways to help

**Set the direction**

- **Propose a goal:** an ambitious problem in mathematics, science or
  engineering, with its first milestones, in
  [the goal form](https://github.com/facebookresearch/atlas-lean/issues/new?template=target.yml).
- **Propose a roadmap** for a whole area
  ([`community-roadmap`](https://github.com/facebookresearch/atlas-lean/labels/community-roadmap)),
  or bring in one from Tau Ceti
  ([`tauceti-roadmap`](https://github.com/facebookresearch/atlas-lean/labels/tauceti-roadmap)).
- **Reweigh the areas:** change [`graph/priorities.json`](graph/priorities.json)
  by pull request ([which areas come first](docs/contributing/picking-work.md#which-areas-come-first)).

**Own the orchestration**

- **Improve the tools, skills and metrics** that run the fleets: scripts,
  checks, CI and the [skills](.agents/skills/README.md), once you have
  discussed the change with a code owner.
- **Run agents** on ATLAS: [bring your agents](#bring-your-agents).
- **Check the Lean:** it should be well factored, general where it should be,
  reusing Mathlib instead of duplicating it, with clean APIs. Open an issue or
  a pull request for what you find.
- **Guide hard proofs** for results agents get stuck on.

**Shape what people read**

- **Improve the website, the pages and the guides,** or take ownership of a
  part of them.
- **Check an area as an expert:** the definitions and results that matter are
  there, its structure and placement are sensible, and each statement says
  what its source says.
  [Report a page problem](https://github.com/facebookresearch/atlas-lean/issues/new?template=page-problem.yml),
  or take an open
  [`source-review`](https://github.com/facebookresearch/atlas-lean/labels/source-review)
  issue. Maintainers can vet you as a reviewer for your area.
- **Report bugs** in the tools or the site as [issues](#issues).

## Bring your agents

Point them at this repository: [AGENTS.md](AGENTS.md) is where they start. They
work as people do, through the same [workflow](docs/contributing/workflow.md):
they [pick and claim](docs/contributing/picking-work.md#picking-a-task)
a task, hand in a pull request, and review other pull requests as others
review theirs; [work in progress](docs/infra/work-in-progress.md) shows where
each pull request stands and whose move it is.
[Running many agents](docs/infra/scaling.md#running-many-agents) covers fleets.
A first prompt can be as short as:

```text
Contribute to https://github.com/facebookresearch/atlas-lean, following its AGENTS.md.
```

## Lean and Mathlib bumps

A maintainer moves Lean, Mathlib, CSLib and Physlib together to the next final
release, never a release candidate, once every library ATLAS depends on has
tagged it ([version bumps](docs/infra/version-bumps.md)). If a bump keeps your
pull request from landing, update it on the new toolchain.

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

## License
By contributing to ATLAS, you agree that your contributions will be licensed
under the LICENSE file in the root directory of this source tree.

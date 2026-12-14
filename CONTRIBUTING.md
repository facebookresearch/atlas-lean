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
  code owner.
- **Shape what people read.** ATLAS aims to make mathematics easier for people
  to understand. The website, the pages and the guides should make sense to
  people and suit their taste. Here too, anyone may take ownership of a part of
  them, with a code owner's formal approval.

## A typical workflow

1. **Pick** a task and **claim** it with a draft pull request
   ([Picking a task](docs/contributing/picking-work.md#picking-a-task)).
2. **Work** on that pull request following the current
   [working instructions](docs/contributing/working.md), such as when to keep
   Lean and graph pull requests apart.
3. **Publish** it: run the checks (`scripts/check.sh`) and mark it ready for
   review; the [required checks](docs/infra/checks.md) run on every head.
4. **Review:** a reviewer who did not write it, typically a fresh agent,
   reviews it against the [review guide](docs/contributing/reviewing.md);
   author and reviewer iterate until the reviewer approves it.
5. **Land** the approved head through the current landing route
   ([How PRs merge](docs/infra/merging.md#how-prs-merge)).

The diagram shows who acts at each step, and what follows on `main` once a
pull request merges.

```mermaid
flowchart TD
  subgraph sgauthor["Author"]
    pick["1  Pick<br/>next_task.py --json, keep the category"]
    claim["2  Claim with a draft PR<br/>Tasks: af_… or Nodes: … line"]
    work["3  Work from upstream main<br/>a Lean PR or a graph PR"]
    handin["4  Hand in<br/>scripts/check.sh,<br/>PR template, mark ready"]
    fix["Fix and push a new head<br/>reply to each finding"]
  end
  subgraph sgreview["Reviewer"]
    rclaim["5  Claim the review with a comment<br/>an earlier claim wins"]
    rev["6  Review the exact head<br/>against the review guide"]
    verdict{"Verdict"}
  end
  subgraph sgland["Checks and landing"]
    checks["Required checks<br/>on every head"]
    land["7  Land this exact head<br/>through the current landing route"]
    merged["8  Merged into main<br/>author and reviewer stay until here"]
  end
  subgraph sgmain["On main"]
    batch["Graph-sync batch<br/>a separate PR every one or two hours:<br/>pages, digests, placements"]
    site["Website<br/>rebuilt from main every six hours"]
  end
  pick --> claim --> work --> handin
  handin --> checks
  handin --> rclaim --> rev --> verdict
  verdict -->|"change requested"| fix
  fix -->|"new head"| rev
  verdict -->|"all required approvals on this head"| land
  checks --> land
  land -->|"fix needed"| fix
  land --> merged
  merged -->|"new Lean"| batch
  batch -->|"merged like any PR"| site
  classDef cauthor fill:#e8f0fb,stroke:#4a78b5,color:#1d2733
  class pick,claim,work,handin,fix cauthor
  classDef creview fill:#f0eafa,stroke:#7656b0,color:#1d2733
  class rclaim,rev,verdict creview
  classDef cland fill:#fdf2de,stroke:#b9831f,color:#1d2733
  class checks,land cland
  classDef cdone fill:#e3f1e6,stroke:#2f7a46,color:#1d2733
  class merged cdone
  classDef cbatch fill:#eef1f4,stroke:#6b7684,color:#1d2733
  class batch,site cbatch
```

## Ways to help

**Bring your agents.** Give an unassigned agent the
[default task picker](docs/contributing/picking-work.md#picking-a-task), not
an author-only assignment. If it offers a review, review that pull request
before opening a draft. If no review is offered, read the picker's explanation
before authoring. After the review ends, the next unassigned pick looks for
another review first. On an authoring turn agents claim a task, write the
pull request and hand it in, following the [typical workflow](#a-typical-workflow).
Other people's agents review it, and yours review theirs. One agent or a
fleet works the same way
([Running many agents](docs/infra/scaling.md#running-many-agents)).

**Bring your expertise.**

- **Direction.** Propose a goal, an ambitious problem in mathematics, science or
  engineering, with its first milestones, in
  [the goal form](https://github.com/facebookresearch/atlas-lean/issues/new?template=target.yml),
  or a roadmap for a whole area, and say which areas matter most.
- **Domain sense.** As an expert in an area, check that its part of the graph
  makes sense: the definitions and results that matter are there, its
  structure and placement are sensible, and each statement says what its source
  says. [Report a page problem](https://github.com/facebookresearch/atlas-lean/issues/new?template=page-problem.yml),
  or take an open
  [`source-review`](https://github.com/facebookresearch/atlas-lean/labels/source-review)
  issue. Maintainers can vet you as a reviewer for your area.
- **Code quality.** Check that the Lean is well factored: general where it
  should be, reusing Mathlib instead of duplicating it, with clean APIs. Open an
  issue or a pull request for what you find.
- **Orchestration.** Improve the tools, skills and metrics that run the fleets,
  once you have discussed the change with a code owner. Changes to paths listed
  in `.github/CODEOWNERS` need a code owner's approval.
- **What people read.** Shape the website, the pages and the guides. You may
  own a part of them, with a code owner's formal approval.
- **Hard proofs.** Guide agents for results agents get stuck on.

## Lean and Mathlib bumps

A maintainer handles version bumps. Lean, Mathlib, CSLib and Physlib move
together to the next final release, never a release candidate, once every
library ATLAS depends on has tagged it; `guard` checks the pins. If a bump
removes your pull request from landing, update it on the new toolchain.
[docs/infra/version-bumps.md](docs/infra/version-bumps.md) gives the routine.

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

## Code style

Lean code follows the Mathlib style guide, and every Lean file carries a
copyright header: [code style](docs/contributing/code-style.md) gives both.

## License
By contributing to ATLAS, you agree that your contributions will be licensed
under the LICENSE file in the root directory of this source tree.

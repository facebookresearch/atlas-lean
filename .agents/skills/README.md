# ATLAS skills

A skill gives the steps of one job on ATLAS, for an AI agent or a person to follow. Find your
job in the table and follow its skill to the end. The rules are in the
[docs](../../docs/README.md) it links, so a rule changes in one place.

First read [AGENTS.md](../../AGENTS.md), which says how to get a task,
[atlas-security](atlas-security/SKILL.md) as it stands on upstream `main`, and
[Working safely](../../docs/infra/scaling.md#working-safely), which says when to stop. An
author then follows one route, from pick to merge, whatever the task; a graph change is one
step of it.

| Skill | Use it for |
| --- | --- |
| [atlas-security](atlas-security/SKILL.md) | Read first, before any other work: working safely |
| [atlas-solve-issue](atlas-solve-issue/SKILL.md) | Taking a task or an issue as its author, from pick to merge: a statement, a proof or a graph change |
| [atlas-graph-pr](atlas-graph-pr/SKILL.md) | Changing the graph within that route: expanding nodes, moving pages, editing annotations or links |
| [atlas-review-pr](atlas-review-pr/SKILL.md) | Reviewing a pull request from claim to merge |
| [atlas-code-style](atlas-code-style/SKILL.md) | Writing or reviewing Lean, scripts or Markdown: the code style guide |
| [atlas-quoting-sources](atlas-quoting-sources/SKILL.md) | Writing or reviewing text that draws on a source: own words, and verbatim text only under a permissive license |
| [atlas-redteam](atlas-redteam/SKILL.md) | Running an opt-in red-team sweep round against ATLAS |

atlas-redteam runs only when its operator asks for a round. One more skill,
[atlas-merge-task](atlas-merge-task/SKILL.md), is for maintainers merging approved pull
requests, and runs only when they assign it. Authors and reviewers don't need it.

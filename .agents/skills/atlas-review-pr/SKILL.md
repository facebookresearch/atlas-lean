---
name: atlas-review-pr
description: Use when you review an ATLAS pull request, or look for one to review.
---

# Review an ATLAS pull request

An independent review checks that a change says and proves what it claims before it lands.
Read [atlas-security](../atlas-security/SKILL.md) on upstream `main` first. If you have no
pull request yet, [Taking a review](../../../docs/contributing/reviewing.md#taking-a-review)
says how to find one.

Once you have one, read this skill, atlas-security,
[Reviewing](../../../docs/contributing/reviewing.md) and the rules it links as they stand on
the pull request's base branch (usually `main`), never on its head.

1. **Pick and claim** as
   [Taking a review](../../../docs/contributing/reviewing.md#taking-a-review)
   says, even for a review you were asked for.
2. **Review** its exact head against Reviewing: the whole diff, each changed
   statement clause by clause, and what a Lean pull request carries for the
   graph. In this order:
   1. Record the base and head commits, the changed files and the claimed
      scope.
   2. For a mathematical change, state the intended claim in ordinary language, inspect its
      authoritative source when applicable, and compare the statement with it
      ([Mathematical faithfulness](../../../docs/contributing/formalising.md#mathematical-faithfulness)).
   3. For a new declaration or page, search for equivalent or stronger ones
      ([Searching the wiki](../../../docs/graph/pages.md#searching-the-wiki)).
   4. Build changed Lean modules with narrow imports, then run `scripts/check.sh` when
      feasible, only where no secret is reachable
      ([atlas-security](../atlas-security/SKILL.md) rule 5). Where you cannot, leave the
      build to CI and say so in your review: `build` is
      [skipped on pull requests](../../../docs/infra/github-ci.md#required-checks) and runs
      later, so a green pull request does not show that its Lean compiles.
   5. Check text drawn from a source against
      [Sources and credits](../../../docs/contributing/sources.md), and Lean,
      scripts and Markdown against
      [Code style](../../../docs/contributing/code-style.md).
   6. For a wiki or graph pull request, also check what
      [Wiki and graph PRs](../../../docs/contributing/reviewing.md#wiki-and-graph-prs)
      lists.
3. **Post** as [Findings and verdict](../../../docs/contributing/reviewing.md#findings-and-verdict)
   says. Approve only once the whole change, pull-request text included,
   passes the checks of Sources and credits.
4. **Stay with it until it merges**
   ([The workflow](../../../docs/contributing/workflow.md#stay-with-it-until-it-merges)).

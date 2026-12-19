# Continuous transfinite diagrams

Let $J$ be a partially ordered set, with an arrow $i\to j$ when $i\le j$, and let $F:J\to C$ be a functor. It is well-order-continuous if the following holds at each nonminimal $m$ that covers no element (for every $j<m$ there is a $k$ with $j<k<m$): the arrows $F(j)\to F(m)$ exhibit $F(m)$ as the colimit over the strict lower interval $j<m$.

## Idea

For a chain of sets built by inclusions, continuity at the first infinite ordinal means taking the union of the finite stages. A new element may enter at a successor, but it cannot first appear at that limit.

## Statements

- [Continuity at limit stages](continuity-at-limit-stages.md) — `CategoryTheory.Functor.IsWellOrderContinuous`.

## In Mathlib

- [Preservation of the colimits at limit stages — `CategoryTheory.Limits.PreservesWellOrderContinuousOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Preorder.lean#L36 "CategoryTheory.Limits.PreservesWellOrderContinuousOfShape")
- [Existence of the colimits needed for iteration — `CategoryTheory.Limits.HasIterationOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Preorder/HasIterationOfShape.lean#L35 "CategoryTheory.Limits.HasIterationOfShape")
- [The canonical cocone of a principal segment — `PrincipalSeg.cocone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Preorder/PrincipalSeg.lean#L27 "PrincipalSeg.cocone")

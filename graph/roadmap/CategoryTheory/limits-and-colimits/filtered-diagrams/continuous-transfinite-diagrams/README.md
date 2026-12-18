# Continuous transfinite diagrams

Let $F:J\to C$ be a functor from a partially ordered set, regarded as a category. It is well-order-continuous if, whenever $m$ is nonminimal and covers no element, the maps $F(j)\to F(m)$ for $j<m$ form a colimit cocone on the restriction to that strict lower interval.

## Idea

For a chain of sets built by inclusions, continuity at the first infinite ordinal means taking the union of the finite stages. A new element may enter at a successor, but it cannot first appear at that limit.

## Statements

- [Continuity at limit stages](continuity-at-limit-stages.md) — `CategoryTheory.Functor.IsWellOrderContinuous`.

## In Mathlib

- [Preservation of the colimits at limit stages — `CategoryTheory.Limits.PreservesWellOrderContinuousOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Preorder.lean#L36 "CategoryTheory.Limits.PreservesWellOrderContinuousOfShape")
- [Existence of the colimits needed for iteration — `CategoryTheory.Limits.HasIterationOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Preorder/HasIterationOfShape.lean#L35 "CategoryTheory.Limits.HasIterationOfShape")
- [The canonical cocone of a principal segment — `PrincipalSeg.cocone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Preorder/PrincipalSeg.lean#L27 "PrincipalSeg.cocone")

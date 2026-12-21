# Strict convexity of a set

Let $K$ be a partially ordered semiring and $E$ a topological space with commutative addition and a scalar action of $K$. A subset $S$ is strictly convex if, for any distinct $x,y\in S$ and positive $a,b\in K$ with $a+b=1$, the point $ax+by$ belongs to the interior of $S$.

## Idea

A square has straight sides: the midpoint of two points on one side is still on the boundary. A round disc has no such boundary segment.

## Statements

- [Positive mixtures of distinct points](positive-mixtures-of-distinct-points.md) (`StrictConvex`)

## In Mathlib

- [Transporting strict convexity across a continuous linear equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/ContinuousLinearEquiv.lean#L38 "ContinuousLinearEquiv.strictConvex_image") (`Mathlib/Analysis/Convex/ContinuousLinearEquiv`, `ContinuousLinearEquiv.strictConvex_image`)
- [Recognising the extreme points outside the interior in a nontrivial real normed space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Strict/Extreme.lean#L72 "StrictConvex.extremePoints_eq_sdiff_interior") (`Mathlib/Analysis/Convex/Strict/Extreme`, `StrictConvex.extremePoints_eq_sdiff_interior`)
- [Locating a weighted barycentre with positive mass at two distinct points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/StrictCombination.lean#L30 "StrictConvex.centerMass_mem_interior") (`Mathlib/Analysis/Convex/StrictCombination`, `StrictConvex.centerMass_mem_interior`)

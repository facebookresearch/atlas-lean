# Strictly convex normed spaces

Let $E$ be a normed space over a partially ordered normed field $K$. The space is strictly convex if every closed ball of strictly positive real radius centred at zero is a strictly convex set over $K$: positive convex combinations of distinct points in the ball lie in its interior.

## Idea

In the real plane with the maximum norm the unit ball has flat sides. Two different points on one side can have their midpoint on that same side; this is what strict convexity excludes.

## Statements

- [Strict convexity of centred closed balls](strict-convexity-of-centred-closed-balls.md) (`StrictConvexSpace`)

## In Mathlib

- [`LinearIsometryEquiv.strictConvex_image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/LinearIsometry.lean#L37 "LinearIsometryEquiv.strictConvex_image") — strict convexity is unchanged by a linear isometric equivalence (`Mathlib/Analysis/Convex/LinearIsometry`).
- [`Sbtw.dist_lt_max_dist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/StrictConvexBetween.lean#L30 "Sbtw.dist_lt_max_dist") — strict distance bounds between points of a real affine segment (`Mathlib/Analysis/Convex/StrictConvexBetween`).

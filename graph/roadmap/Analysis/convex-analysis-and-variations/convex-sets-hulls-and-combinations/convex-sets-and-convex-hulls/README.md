# Convex sets and convex hulls

Let $K$ be a partially ordered semiring and $E$ a $K$-module with commutative addition. The convex hull operation sends a set $S\subseteq E$ to the intersection of all convex sets containing $S$. Convexity means closure under sums $ax+by$ for $x,y$ in the set and nonnegative $a,b$ with $a+b=1$.

## Idea

Starting with the vertices of a triangle in the real plane, the hull fills its edges and its interior. The operation adds only what every convex superset must already contain.

## Statements

- [Convex hull as the smallest convex superset](convex-hull-as-the-smallest-convex-superset.md) (`convexHull`)
- [Convex hulls commute with negation](convex-hulls-commute-with-negation.md) (`convexHull_neg`)

## In Mathlib

- [`Convex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Basic.lean#L53 "Convex") — Convexity as star-convexity at every point of the set (`Mathlib/Analysis/Convex/Basic`).
- [`NNReal.convex_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/NNReal.lean#L40 "NNReal.convex_iff") — Convexity over nonnegative real scalars agrees with real convexity (`Mathlib/Analysis/Convex/NNReal`).

# Convex hulls commute with negation

Let $K$ be a ring equipped with a partial order and let $E$ be a left $K$-module with additive abelian group structure. For a subset $S\subseteq E$, write $-S=\{-x:x\in S\}$ for pointwise negation and $\operatorname{conv}_K(S)$ for its convex hull ([Convex hull as the smallest convex superset](convex-hull-as-the-smallest-convex-superset.md)).

For every $S\subseteq E$,

$$
\operatorname{conv}_K(-S)=-\operatorname{conv}_K(S).
$$

## Sources

Mathlib, [`convexHull_neg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Hull.lean#L213-L215 "convexHull_neg"), with the [scalar and module assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Hull.lean#L186-L192).

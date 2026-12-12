# A local minimum of a convex function is global

Let $E$ be a real topological vector space, not necessarily Hausdorff. Let $B$ be a partially ordered real vector space: addition preserves order, multiplication by nonnegative scalars preserves order, and for a nonnegative vector $b$ the map $t\mapsto tb$ is monotone. Assume multiplication by a positive scalar reflects order: if $t>0$ and $tu\leq tv$, then $u\leq v$.

Let $f\colon E\to B$ be convex on all of $E$. If $a\in E$ is a local minimizer, meaning $f(a)\leq f(x)$ throughout some neighborhood of $a$, then $f(a)\leq f(x)$ for every $x\in E$. No differentiability of $f$ is assumed.

## Sources

- Mathlib, [a local minimum of a convex function on the whole space is global](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Extrema.lean#L82 "IsMinOn.of_isLocalMin_of_convex_univ").

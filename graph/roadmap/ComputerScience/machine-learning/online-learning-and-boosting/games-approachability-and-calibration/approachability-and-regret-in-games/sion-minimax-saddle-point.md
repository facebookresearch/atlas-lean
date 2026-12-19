# Sion's minimax theorem in saddle point form

Let $E$ and $F$ be real topological vector spaces, not necessarily Hausdorff.
Let $X\subseteq E$ and $Y\subseteq F$ be nonempty compact convex sets and
$f:E\times F\to\mathbb R$. Assume that

- for each $y\in Y$, the function $x\mapsto f(x,y)$ is lower semicontinuous on $X$ and quasiconvex there: for every $r\in\mathbb R$, the set $\{x\in X:f(x,y)\le r\}$ is convex;
- for each $x\in X$, the function $y\mapsto f(x,y)$ is upper semicontinuous on $Y$ and quasiconcave there: for every $r\in\mathbb R$, the set $\{y\in Y:f(x,y)\ge r\}$ is convex.

Then there are $a\in X$ and $b\in Y$ such that

$$
f(a,y)\le f(x,b)\qquad\text{for all }x\in X,\ y\in Y.
$$

## Sources

- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Sion.exists_isSaddlePointOn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sion.lean#L526-L547), with the [saddle point condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SaddlePoint.lean#L47-L48) and [quasiconvexity and quasiconcavity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Quasiconvex.lean#L49-L55).

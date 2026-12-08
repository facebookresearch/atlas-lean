# An injective bounded linear map has closed range exactly when it is anti-Lipschitz

Let $K$ be a nontrivially normed field, let $E,F$ be Banach spaces over $K$, and let $f:E\to F$ be bounded, linear, and injective. The range of $f$ is closed in $F$ if and only if there is a constant $A\in\mathbb{R}_{\ge 0}$ such that

$$
d_E(x,y)\le A\,d_F(f(x),f(y))\qquad(x,y\in E).
$$

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`ContinuousLinearMap.isClosed_range_iff_antilipschitz_of_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Banach.lean#L380-L411).

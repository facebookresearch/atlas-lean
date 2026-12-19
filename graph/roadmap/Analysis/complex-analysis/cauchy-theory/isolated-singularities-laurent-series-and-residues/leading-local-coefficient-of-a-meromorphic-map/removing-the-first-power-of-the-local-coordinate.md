# Removing the first power of the local coordinate

Let $K$ be a nontrivially normed field, $E$ a normed $K$-space and $f:K\to E$. If $f$ is meromorphic at $x\in K$ with finite meromorphic order $m\in\mathbb Z$ (the exponent of the local power factor), write $f(z)=(z-x)^m g(z)$ near but not necessarily at $x$, with $g$ analytic at $x$ and $g(x)\ne0$. The trailing coefficient of $f$ at $x$ is $g(x)$. If $f$ is not meromorphic there or its order is infinite, the coefficient is zero. The factor $(z-x)^m$ acts by scalar multiplication on $E$.

Source: Mathlib, [`meromorphicTrailingCoeffAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/TrailingCoefficient.lean#L38 "meromorphicTrailingCoeffAt").

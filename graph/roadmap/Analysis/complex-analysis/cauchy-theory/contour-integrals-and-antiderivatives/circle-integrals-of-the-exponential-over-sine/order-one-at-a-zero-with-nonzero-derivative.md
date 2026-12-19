# Order one at a zero with nonzero derivative

Let $K$ be a nontrivially normed field and $E$ a normed vector space over $K$. Let $f:K\to E$ be analytic at $x\in K$. If $f(x)=0$ and $f'(x)\ne0$, then the analytic order of $f$ at $x$ is one.

The order is infinite for a function vanishing on a neighborhood of $x$. Otherwise it is the nonnegative integer $m$ in a local factorization $f(z)=(z-x)^m g(z)$, where $g$ is analytic at $x$, $g(x)\ne0$ and the product denotes scalar multiplication.

## Sources

- [Mathlib, `AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L363-L369).

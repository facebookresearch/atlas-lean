# Two-sided power bounds at finite analytic order

Let $K$ be a nontrivially normed field, $E$ a normed vector space over $K$, $z_0\in K$ and $f:K\to E$ analytic at $z_0$. Assume that $f$ is not identically zero on any neighborhood of $z_0$. Write $m\ge 0$ for its finite order of vanishing there: the integer for which, near $z_0$, one has $f(z)=(z-z_0)^m g(z)$ by scalar multiplication, with $g:K\to E$ analytic at $z_0$ and $g(z_0)\ne 0$.

There are real constants $c,C>0$ and a neighborhood $U$ of $z_0$ such that for every $z\in U$,

$$
c\,\lVert z-z_0\rVert^m\le \lVert f(z)\rVert\le C\,\lVert z-z_0\rVert^m.
$$

The bounds include $z=z_0$, with $0^0=1$ when $m=0$.

## Sources

- Mathlib, [`AnalyticAt.isTheta_pow_sub` in `Mathlib.Analysis.Analytic.Order`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L126-L133), with the [order conventions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L40-L63) and [local factorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L90-L94). The comparison is [big O in both directions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Asymptotics/Defs.lean#L152-L155), with [positive bounds](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Asymptotics/Basic.lean#L83-L85).

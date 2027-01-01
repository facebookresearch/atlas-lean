# The constant coefficient gives the value at the centre

Let $E$ and $F$ be normed spaces over a nontrivially normed field $K$, let $f:E\to F$ and $x\in E$, and let $p=(p_n)_{n\ge 0}$ be a formal power series with continuous $n$-linear coefficients $p_n:E^n\to F$. Its radius of convergence $R\in[0,\infty]$ is the supremum of the real numbers $s\ge 0$ for which $\|p_n\|s^n$ is bounded in $n$, using the operator norm.

Suppose there is a radius $0<r\leq R$, possibly infinite, such that for every $h\in E$ with $\|h\|<r$ the series

$$
\sum_{n=0}^{\infty}p_n(h,\ldots,h)
$$

converges unconditionally to $f(x+h)$. Then $p_0(v)=f(x)$ for every $v\in E^0$, where $E^0$ consists of the empty tuple.

## Sources

- Mathlib, [`HasFPowerSeriesAt.coeff_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L434-L437), with [the power series hypothesis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L73-L95) and [the radius of convergence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/ConvergenceRadius.lean#L109-L110).

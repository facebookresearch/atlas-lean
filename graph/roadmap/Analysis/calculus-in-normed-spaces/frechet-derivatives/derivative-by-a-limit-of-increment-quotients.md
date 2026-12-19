# Derivative as a limit of increment quotients

Let $K$ be a nontrivially normed field, $F$ a normed vector space over $K$, $f:K\to F$, $x\in K$ and $v\in F$. The function $f$ has derivative $v$ at $x$, meaning that its Fréchet derivative is $h\mapsto hv$, if and only if

$$
\lim_{h\to0,\ h\ne0} h^{-1}\bigl(f(x+h)-f(x)\bigr)=v.
$$

Here $h$ ranges over $K$ and multiplication by $h^{-1}$ is scalar multiplication in $F$.

## Sources

- [Mathlib, `hasDerivAt_iff_tendsto_slope_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Slope.lean#L82-L85).

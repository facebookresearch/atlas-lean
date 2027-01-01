# Avoidance of a fixed value near a point where the derivative is bounded below

Let $K$ be a nontrivially normed field and let $E$ and $F$ be normed vector spaces over $K$. Let $f:E\to F$ have [Fréchet derivative at a point](../derivative-at-a-point.md) $x\in E$ given by the continuous $K$-linear map $A:E\to F$. Suppose there is a real constant $C\ge0$ such that for all $u,v\in E$,

$$
\|u-v\|\le C\,\|Au-Av\|.
$$

For each $c\in F$ there is a radius $\delta>0$ such that

$$
0<\|z-x\|<\delta\quad\Longrightarrow\quad f(z)\ne c
\qquad (z\in E).
$$

The radius may depend on $c$, which may equal $f(x)$.

## Sources

- [Mathlib, `HasFDerivAt.eventually_ne`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Equiv.lean#L357-L359).

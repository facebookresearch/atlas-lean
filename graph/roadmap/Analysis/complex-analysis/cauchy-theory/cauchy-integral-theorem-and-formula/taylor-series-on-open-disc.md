# Taylor series of a holomorphic function on an open disc

Let $E$ be a complex Banach space, let $c\in\mathbb C$ and $r\in[0,\infty]$, and let $D=\{z\in\mathbb C:|z-c|<r\}$, which is the whole plane when $r=\infty$ and empty when $r=0$. Let $f\colon\mathbb C\to E$ be complex differentiable at every point of $D$, and write $f^{(n)}(c)$ for its $n$-th complex derivative at $c$. Then for every $z\in D$ the series

$$\sum_{n\ge 0}\frac{(z-c)^n}{n!}\,f^{(n)}(c)$$

converges unconditionally in $E$ to $f(z)$.

## Sources

- Mathlib, `Complex.hasSum_taylorSeries_on_eball` in `Mathlib.Analysis.Complex.TaylorSeries`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/TaylorSeries.lean#L87-L88>.

# Cauchy's theorem for cycles

Let $U\subseteq\mathbb C$ be open and let $f:U\to\mathbb C$ be holomorphic. For each index $j$ in a finite set $J$, let $\gamma_j:[0,1]\to U$ be a closed piecewise $C^1$ path and let $m_j\in\mathbb Z$. The paths can have different base points. Here piecewise $C^1$ means continuously differentiable on each piece of a finite subdivision, with one-sided derivatives at its endpoints; a path may have zero velocity.

Write $n(\gamma_j;a)$ for the winding number of $\gamma_j$ about $a$ off its trace, namely $(2\pi i)^{-1}\int_{\gamma_j}(z-a)^{-1}\,dz$. The cycle is null-homologous in $U$ when its total winding number vanishes outside $U$:

$$\sum_{j\in J}m_j\,n(\gamma_j;a)=0\qquad\text{for every }a\in\mathbb C\setminus U.$$

Under this hypothesis,

$$\sum_{j\in J}m_j\int_{\gamma_j} f(z)\,dz=0.$$

Only the weighted sum of winding numbers must vanish, not the winding number of each path separately. The empty family gives an empty sum on each side of the argument.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=98), v1.10 (November 5, 2026), §4.2, Theorem 4.2.3 and its proof, printed p. 98. See Definition 3.2.5 (p. 61) for cycle representatives and Definition 4.1.1 (p. 94) for the winding number. Lebl requires nonzero velocities on each piece, including its one-sided endpoint velocities ([Definition 3.1.1, p. 52](https://www.jirka.org/ca/ca.pdf#page=52)); the [linked theorem](https://github.com/facebookresearch/atlas-lean/blob/cbf6e033f2508778238586d04e90e1ed4aa72752/MathlibExt/Analysis/Complex/CauchyHomology.lean#L157-L167) also covers piecewise $C^1$ paths without this regularity requirement.

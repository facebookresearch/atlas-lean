# Diekmann-Heijmans-Thieme stability of the cell size distribution

In a size-structured cell population with equal binary fission, the normalized size distribution converges to a stable distribution unless doubling times are size independent, in which case it converges to a periodic orbit, possibly constant.

Let cells of size $x \in [a/2, 1)$, with $0 < a < 1$, grow at rate $g(x)$ and divide into two equal halves at rate $b(x)$, where $g$ is continuous and positive on $[a/2, 1]$, $b$ is continuous and nonnegative on $[a/2, 1)$, $b = 0$ on $[a/2, a)$, $b > 0$ on $(a, 1)$ and $\int_a^1 b(x)/g(x)\,dx = \infty$ (so $b$ is unbounded near $1$ and every cell divides before reaching size $1$). The density satisfies $n_t + (gn)_x = -b(x)n + 4b(2x)n(t, 2x)$ on $(a/2, 1)$, with $b(2x) = 0$ for $2x \ge 1$, the boundary condition $n(t, a/2) = 0$, and nonnegative nonzero initial data in $L^1$.

**Theorem (Diekmann, Heijmans and Thieme, 1984).** If $g(2x) \ne 2g(x)$ for some $x \in [a/2, 1/2]$, there are $\lambda \in \mathbb{R}$, a positive stable size distribution $N$ and a positive functional $\phi$ such that, in $L^1$,

$$
e^{-\lambda t}n(t, \cdot) \longrightarrow \Bigl(\int\phi\,n_0\Bigr)N \quad (t \to \infty).
$$

If $g(2x) = 2g(x)$ on $[a/2, 1/2]$ (for example $g(x) = cx$, or $g(x) = xh(\log_2x)$ with $h > 0$ continuous and $1$-periodic), every cell takes the same time $T = \int_x^{2x}d\xi/g(\xi)$ to double, division preserves this phase, and $e^{-\lambda t}n(t, \cdot)$ converges instead to a $T$-periodic orbit determined by $n_0$, which is constant only for special initial data such as multiples of $N$.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem](../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Sharpe–Lotka–Feller renewal theorem](../../../Biology/population-dynamics/matrix-population-models/tendsto-exp-neg-mul-births.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The size-structured cell division equation, its boundary convention and its positive semigroup.
2. Spectral analysis: the stable size distribution and the role of the condition g(2x) = 2g(x).
3. Asynchronous exponential growth in the non-resonant case and the periodic limit in the resonant case.

## Sources

- [O. Diekmann, H. J. A. M. Heijmans and H. R. Thieme, *On the stability of the cell size distribution*, J. Math. Biol. 19 (1984), 227-248](https://doi.org/10.1007/BF00277748)

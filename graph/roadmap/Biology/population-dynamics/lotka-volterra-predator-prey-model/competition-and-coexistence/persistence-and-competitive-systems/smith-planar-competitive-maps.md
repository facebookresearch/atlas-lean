# Smith's theorem on planar competitive and cooperative difference equations

For a planar competitive map that also reflects the componentwise order, every forward orbit is eventually componentwise monotone, so orbits with compact closure converge to fixed points.

Let $R \subseteq \mathbb{R}^2$, let $\le_{se}$ be the southeast order ($x \le_{se} y$ iff $x_1 \le y_1$ and $x_2 \ge y_2$) and $\le_{ne}$ the componentwise order ($x \le_{ne} y$ iff $x_1 \le y_1$ and $x_2 \le y_2$). Let $T : R \to R$ be continuous and competitive, $x \le_{se} y \Rightarrow T(x) \le_{se} T(y)$, and assume condition (O+): $T(x) \le_{ne} T(y) \Rightarrow x \le_{ne} y$ for $x, y \in R$ (in particular $T$ is injective). For a linear map $T(z) = Mz$ with $m_{11}, m_{22} > 0$, $m_{12}, m_{21} \le 0$ and $\det M > 0$, both conditions hold, since $M^{-1}$ is entrywise nonnegative.

**Theorem (Smith, 1998).** For every $z \in R$ the sequence $T^n(z)$ is eventually componentwise monotone; hence if its forward orbit has compact closure in $R$, it converges to a fixed point:

$$
\lim_{n \to \infty}T^n(z) = z^*, \qquad T(z^*) = z^*.
$$

If instead $T$ satisfies (O−), $T(x) \le_{ne} T(y) \Rightarrow y \le_{ne} x$, then the even iterates $T^{2n}(z)$ are eventually componentwise monotone and orbits with compact closure converge to fixed points or period-two orbits; the map $T(x, y) = (1 - y, 1 - x)$ on $[0, 1]^2$ is competitive, satisfies (O−) and has the two-cycle $(0, 0) \leftrightarrow (1, 1)$.

## Depends on

None.

## Proof depends on

- [Monotone bounded sequences of symmetric matrices converge](../../../../../LinearAlgebra/positive-definite-matrices/tendsto-of-monotone-loewner.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Competitive maps in the plane and the two order conditions (O+) and (O−).
2. Comparison of z and T(z): under (O+) the relative position of successive iterates is preserved, forcing eventual componentwise monotonicity.
3. Convergence of bounded monotone sequences to fixed points, and the period-two alternative under (O−).

## Sources

- [H. L. Smith, *Planar competitive and cooperative difference equations*, J. Difference Equ. Appl. 3 (1998), 335-357](https://doi.org/10.1080/10236199708808108)

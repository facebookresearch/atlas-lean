# Termwise integration of a power series along a path

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$ whose radius of convergence $R$ satisfies $R > 0$ (possibly $R = \infty$), and let $D = \{z \in \mathbb{C} : |z - z_0| < R\}$. Let $\gamma \colon [a, b] \to \mathbb{C}$ be a piecewise smooth path whose image lies in $D$: $\gamma$ is continuous, and there are $a = t_0 < t_1 < \dots < t_m = b$ such that on each $[t_{j-1}, t_j]$ it is differentiable with continuous, nowhere-zero derivative. For $g$ continuous on the image of $\gamma$, write $\int_\gamma g(z)\,dz = \sum_{j=1}^{m} \int_{t_{j-1}}^{t_j} g(\gamma(t))\,\gamma'(t)\,dt$. Then the series of integrals $\sum_{k \ge 0} \int_\gamma c_k (z - z_0)^k\,dz$ converges, and

$$
\int_\gamma \sum_{k \ge 0} c_k (z - z_0)^k \, dz = \sum_{k \ge 0} \int_\gamma c_k (z - z_0)^k \, dz .
$$

In particular, if $\gamma$ is closed, that is $\gamma(a) = \gamma(b)$, then $\int_\gamma \sum_{k \ge 0} c_k (z - z_0)^k \, dz = 0$.

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Radius of convergence of a complex power series](radius-of-convergence.md)

## Proof depends on

- [Existence of the radius of convergence](existence-of-the-radius-of-convergence.md)
- [The sum of a power series is continuous on its disc of convergence](continuity-of-the-sum-of-a-power-series.md)
- [Fundamental theorem of contour integration](../../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md)

## Sources

- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 7.4.10 (§7.4, p. 114); piecewise smooth paths and integrals along them as in Definition 1.4.11 (§1.4, pp. 13–14) and Definition 4.1.1 (§4.1, pp. 60–61), <https://matthbeck.github.io/papers/complex.pdf>.

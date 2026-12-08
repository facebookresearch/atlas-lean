# Constant-speed geodesics in the quadratic Wasserstein space

McCann's displacement interpolations are precisely the constant-speed geodesics of the metric space $(\mathcal{P}_2(\mathbb{R}^d), W_2)$: every displacement interpolant satisfies $W_2(\mu_s, \mu_t) = |t - s|\, W_2(\mu_0, \mu_1)$, and conversely every constant-speed $W_2$-geodesic arises from an optimal coupling.

**Theorem.** Let $d \ge 1$ and let $\mu_0, \mu_1 \in \mathcal{P}_2(\mathbb{R}^d)$ be Borel probability measures with finite second moments.

1. **Displacement interpolants are constant-speed geodesics:** For any optimal quadratic coupling $\pi \in \Pi(\mu_0, \mu_1)$, the [McCann displacement interpolation](mccann-displacement-interpolation.md) $\mu_t = (e_t)_\# \pi$ ($t \in [0, 1]$) satisfies

$$
W_2(\mu_s, \mu_t) = |t - s|\, W_2(\mu_0, \mu_1) \qquad \text{for all } 0 \le s, t \le 1.
$$

2. **Converse characterization:** Conversely, if $(\mu_t)_{t \in [0, 1]}$ is any constant-speed geodesic in $(\mathcal{P}_2(\mathbb{R}^d), W_2)$ (i.e., $W_2(\mu_s, \mu_t) = |t - s|\, W_2(\mu_0, \mu_1)$ for all $0 \le s, t \le 1$), then there exists an optimal quadratic coupling $\pi \in \Pi(\mu_0, \mu_1)$ such that $\mu_t = (e_t)_\# \pi$ for all $t \in [0, 1]$. When $\mu_0 \ll \mathcal{L}^d$, the geodesic between $\mu_0$ and $\mu_1$ is unique.

**Proof sketch.** For (1), $(e_s, e_t)_\# \pi$ couples $\mu_s$ and $\mu_t$ with squared cost $\iint |(t - s)(y - x)|^2\, d\pi = (t - s)^2 W_2^2(\mu_0, \mu_1)$, so $W_2(\mu_s, \mu_t) \le |t - s|\, W_2(\mu_0, \mu_1)$. Combining with the triangle inequality $W_2(\mu_0, \mu_1) \le W_2(\mu_0, \mu_s) + W_2(\mu_s, \mu_t) + W_2(\mu_t, \mu_1)$ (for $s \le t$) forces equality throughout. For (2), iterating the gluing lemma on dyadic partitions $k 2^{-n}$ and applying tightness yields a dynamical plan $\boldsymbol{\eta}$ on $C([0,1]; \mathbb{R}^d)$ concentrated on constant-speed Euclidean line segments; pushing $\boldsymbol{\eta}$ forward to endpoints $(e_0, e_1)$ gives the optimal coupling $\pi$.

## Depends on

- [McCann's displacement interpolation](mccann-displacement-interpolation.md)
- [Triangle inequality for the Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Gluing lemma](../wasserstein-distances/wasserstein-distance/exists-gluing.md)

## Proof depends on

- [McCann's displacement interpolation](mccann-displacement-interpolation.md)
- [Triangle inequality for the Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Gluing lemma](../wasserstein-distances/wasserstein-distance/exists-gluing.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)

## Sources

- L. Ambrosio, N. Gigli, and G. Savaré, [*Gradient Flows in Metric Spaces and in the Space of Probability Measures*](https://doi.org/10.1007/978-3-7643-8722-8), 2nd ed., Birkhäuser, 2008: Chapter 7, Theorem 7.2.2.
- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer, 2009: Chapter 7, Corollary 7.22.

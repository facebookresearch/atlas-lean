# Moments of Gaussian multiplicative chaos and the KPZ scaling relation

For subcritical Gaussian multiplicative chaos $M_\gamma$ ($0 < \gamma < \sqrt{2d}$), positive moments $\mathbb{E}[M_\gamma(U)^q]$ are finite iff $q < 2d / \gamma^2$, and fractal dimensions satisfy the Duplantier–Sheffield KPZ scaling relation.

Let $M_\gamma$ be the subcritical Gaussian multiplicative chaos measure on a bounded domain $D \subset \mathbb{R}^d$ with $0 < \gamma < \sqrt{2d}$.

1. **Moment thresholds:** for every nonempty open set $U \Subset D$, $\mathbb{E}[M_\gamma(U)^q] < \infty$ for all $q < 0$ and for positive $q > 0$ if and only if $q < 2d / \gamma^2$.

2. **Duplantier–Sheffield KPZ scaling relation ($d = 2$, $0 < \gamma < 2$):** if a random fractal $X \subset D$ independent of the continuum GFF $h$ has Euclidean scaling exponent $x_0 \in [0, 1]$ (Minkowski dimension $2 - 2 x_0$), then its quantum scaling exponent $\Delta \in [0, 1]$ measured with respect to the $\gamma$-LQG measure $M_\gamma$ satisfies

    $$
    x_0 = \frac{\gamma^2}{4}\Delta^2 + \left(1 - \frac{\gamma^2}{4}\right)\Delta.
    $$

## Depends on

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Proof depends on

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Expansion

Split the theorem into three sub-results:
1. **Kahane's convexity inequality:** compare expectations of convex functionals of multiplicative chaos across covariance kernels with $K_1 \le K_2$.
2. **Exact moment threshold $q < 2d/\gamma^2$:** reduce via Kahane's inequality to a scale-invariant multiplicative cascade and apply the Biggins martingale $L^q$-convergence criterion.
3. **KPZ box-counting proof (Duplantier–Sheffield):** compute the expected number of quantum $\delta$-balls covering $X$ using Girsanov rooting at a typical point of $M_\gamma$.

## Sources

- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218), Section 2, Theorem 2.11 and Section 4, Theorem 4.1.
- B. Duplantier and S. Sheffield, *Liouville quantum gravity and KPZ*, Invent. Math. 185 (2011), 333–393, Theorem 1.1, [Springer](https://doi.org/10.1007/s00222-010-0308-1).

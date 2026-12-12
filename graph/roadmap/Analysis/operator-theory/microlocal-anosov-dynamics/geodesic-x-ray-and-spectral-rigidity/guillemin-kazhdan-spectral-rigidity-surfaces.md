# Guillemin–Kazhdan and Croke–Sharafutdinov deformational spectral rigidity

Any smooth one-parameter family $(g_t)_{t \in (-\varepsilon, \varepsilon)}$ of Laplace-isospectral smooth Riemannian metrics of strictly negative sectional curvature on a closed manifold $M$ of dimension $n \ge 2$ is trivial: there exists a smooth isotopy $(\psi_t)$ with $\psi_0 = \mathrm{id}_M$ such that $\psi_t^* g_t = g_0$ for all $t$.

Let $M$ be a closed connected smooth manifold of dimension $n \ge 2$, and let $(g_t)_{t \in (-\varepsilon, \varepsilon)}$ be a smooth one-parameter family of Riemannian metrics on $M$ with strictly negative sectional curvature $K_{g_t} < 0$ everywhere. Assume that the metrics $g_t$ are **Laplace-isospectral**: the nonnegative Laplace–Beltrami operators $-\Delta_{g_t}$ on $L^2(M, d\mathrm{vol}_{g_t})$ have the exact same sequence of eigenvalues (counted with multiplicity) for all $t \in (-\varepsilon, \varepsilon)$.

**Theorem (Guillemin–Kazhdan for $n = 2$; Croke–Sharafutdinov for $n \ge 2$).** The family $(g_t)$ is trivial: there exists a smooth family of diffeomorphisms $\psi_t : M \to M$ ($t \in (-\varepsilon, \varepsilon)$) with $\psi_0 = \mathrm{id}_M$ such that

$$
\psi_t^* g_t = g_0 \qquad \text{for all } t \in (-\varepsilon, \varepsilon).
$$

## Expansion

A complete expansion of this deformational spectral rigidity theorem should establish:

- **Duistermaat–Guillemin wave-trace / Poisson relation and non-cancellation:** show that the singular support of $\operatorname{tr}(e^{-i s \sqrt{-\Delta_{g_t}}})$ as a distribution in the wave time $s \in \mathbb{R}$ lies in the set of closed-geodesic lengths, and that under $K_{g_t} < 0$ every closed geodesic has Morse index $0$ so wave-trace singularities cannot cancel; hence the length spectrum (and by discreteness along the continuous deformation, the marked length spectrum $\mathcal{L}_{g_t}$) is constant in $t$.
- **Infinitesimal tensor tomography and smooth potential selection:** apply the first-variation formula ($I_2^{g_t} \dot{g}_t = 0$) and $s$-injectivity of $I_2^{g_t}$ on negatively curved manifolds to obtain $\dot{g}_t = \mathcal{L}_{Y_t} g_t = 2 D_{g_t} Y_t^\flat$, choosing $Y_t$ smoothly in $t$ via the solenoidal-potential decomposition (noting $\ker D_{g_t} = \{0\}$ for $K_{g_t} < 0$).
- **Moser isotopy integration:** integrate the smooth time-dependent vector field $-Y_t$ on compact $M$ to construct the isotopy $\psi_t$ with $\psi_0 = \mathrm{id}_M$ and $\psi_t^* g_t = g_0$.

## Depends on

- [First variation of the marked length spectrum](first-variation-of-marked-length-spectrum.md)
- [Solenoidal injectivity on closed manifolds of nonpositive curvature](s-injectivity-nonpositive-curvature-closed-manifolds.md)
- [Geodesic flows on negatively curved manifolds are contact Anosov](../anosov-and-contact-flows/geodesic-flow-negative-curvature-is-contact-anosov.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [First variation of the marked length spectrum](first-variation-of-marked-length-spectrum.md)
- [Solenoidal injectivity on closed manifolds of nonpositive curvature](s-injectivity-nonpositive-curvature-closed-manifolds.md)
- [Symmetric tensor fields and solenoidal-potential decomposition](symmetric-tensor-fields-and-potential-solenoidal-decomposition.md)
- [Geodesic flows on negatively curved manifolds are contact Anosov](../anosov-and-contact-flows/geodesic-flow-negative-curvature-is-contact-anosov.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Sources

- V. Guillemin and D. Kazhdan, *Some inverse spectral results for negatively curved 2-manifolds*, Topology 19 (1980), no. 3, 301–312, Theorem 1, [DOI: 10.1016/0040-9383(80)90015-4](https://doi.org/10.1016/0040-9383(80)90015-4).
- C. B. Croke and V. A. Sharafutdinov, *Spectral rigidity of a compact negatively curved manifold*, Topology 37 (1998), no. 6, 1265–1273, Theorem 1.1, [DOI: 10.1016/S0040-9383(97)00086-4](https://doi.org/10.1016/S0040-9383(97)00086-4).

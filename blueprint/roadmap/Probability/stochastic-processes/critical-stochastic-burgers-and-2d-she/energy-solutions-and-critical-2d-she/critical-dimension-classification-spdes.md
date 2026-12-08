# Scaling-critical dimension $d = 2$ for stochastic Burgers, KPZ, and multiplicative SHE

Under diffusive space-time rescaling $(t, x) \mapsto (\varepsilon^{-2} t, \varepsilon^{-1} x)$, the multiplicative SHE, KPZ, and conservative stochastic Burgers equations are simultaneously scale-invariant (critical) in spatial dimension $d = 2$, where the coupling constant is dimensionless.

Let $d \ge 1$ and let $\xi$ be $(d + 1)$-dimensional space-time white noise, which obeys the exact distributional scaling identity $\xi(\varepsilon^{-2} t, \varepsilon^{-1} x) \stackrel{d}{=} \varepsilon^{(d + 2)/2} \xi(t, x)$ for every $\varepsilon > 0$.

**Lemma (Criticality at $d = 2$).** Under the diffusive rescaling $(t, x) \mapsto (\varepsilon^{-2} t, \varepsilon^{-1} x)$:

1. *(Multiplicative SHE.)* For $u_\varepsilon(t, x) := u(\varepsilon^{-2} t, \varepsilon^{-1} x)$ where $\partial_t u = \frac{1}{2}\Delta u + \lambda u \xi$, the rescaled field solves $\partial_t u_\varepsilon = \frac{1}{2}\Delta u_\varepsilon + \lambda \varepsilon^{(d - 2)/2} u_\varepsilon \tilde{\xi}$.
2. *(KPZ equation.)* For $h_\varepsilon(t, x) := \varepsilon^{(2 - d)/2} h(\varepsilon^{-2} t, \varepsilon^{-1} x)$ where $\partial_t h = \frac{1}{2}\Delta h + \lambda \langle \nabla h, Q \nabla h \rangle + \xi$, the rescaled field solves $\partial_t h_\varepsilon = \frac{1}{2}\Delta h_\varepsilon + \lambda \varepsilon^{(d - 2)/2} \langle \nabla h_\varepsilon, Q \nabla h_\varepsilon \rangle + \tilde{\xi}$.
3. *(Conservative stochastic Burgers.)* For $\eta_\varepsilon(t, x) := \varepsilon^{-d/2} \eta(\varepsilon^{-2} t, \varepsilon^{-1} x)$ (preserving the spatial white-noise law) where $\partial_t \eta = \frac{1}{2}\Delta \eta + \lambda (\mathfrak{w} \cdot \nabla)(\eta^2) + (-\Delta)^{1/2} \xi$, the rescaled field solves $\partial_t \eta_\varepsilon = \frac{1}{2}\Delta \eta_\varepsilon + \lambda \varepsilon^{(d - 2)/2} (\mathfrak{w} \cdot \nabla)(\eta_\varepsilon^2) + (-\Delta)^{1/2} \tilde{\xi}$.

In all three equations the large-scale ($\varepsilon \downarrow 0$) effective coupling scales as $\lambda_{\mathrm{eff}}(\varepsilon) = \lambda \varepsilon^{(d - 2)/2}$: growing at large scales (subcritical/super-renormalizable at UV scales) for $d = 1$, **critical** (dimensionless coupling $\varepsilon^0 = 1$, logarithmic divergences) at $d = 2$, and vanishing at large scales (supercritical, Gaussian/diffusive at large scales for small $\lambda$) for $d \ge 3$.

## Depends on

- [Mollified 2D stochastic heat equation and critical logarithmic coupling phase transition](mollified-2d-stochastic-heat-equation-and-critical-coupling.md)
- [Stationary energy solutions of the 1D stochastic Burgers equation](stationary-1d-stochastic-burgers-and-energy-solutions.md)

## Proof depends on

- [Mollified 2D stochastic heat equation and critical logarithmic coupling phase transition](mollified-2d-stochastic-heat-equation-and-critical-coupling.md)
- [Stationary energy solutions of the 1D stochastic Burgers equation](stationary-1d-stochastic-burgers-and-energy-solutions.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Section 1, [Wiley](https://doi.org/10.1002/cpa.22108).
- G. Cannizzaro, M. Gubinelli, and F. Toninelli, *Gaussian fluctuations for the stochastic Burgers equation in dimension $d \ge 2$*, Comm. Math. Phys. 405 (2024), article 89, Section 1, [Springer](https://doi.org/10.1007/s00220-024-04966-z).

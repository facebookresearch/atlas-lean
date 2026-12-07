# Lifson–Jackson harmonic-mean formula for periodic diffusivity

One-dimensional Brownian motion in a smooth $1$-periodic potential $V$ homogenizes to a Brownian motion whose exact effective diffusivity is given by the Lifson–Jackson harmonic-mean formula $D_{\mathrm{eff}} = (\int_0^1 e^{V(y)}\,dy \cdot \int_0^1 e^{-V(y)}\,dy)^{-1}$.

Let $V \in C^\infty(\mathbb{T}^1, \mathbb{R})$ be a smooth $1$-periodic potential and let $(X^\varepsilon_t)_{t \ge 0}$ solve $dX^\varepsilon_t = -\varepsilon^{-1} V'(X^\varepsilon_t/\varepsilon)\,dt + \sqrt{2}\,dW_t$ with $X^\varepsilon_0 = x_0 \in \mathbb{R}$. Note that $\int_0^1 e^{V(y)}\,dy > 0$ and $\int_0^1 e^{-V(y)}\,dy > 0$ because $e^{\pm V}$ is strictly positive and smooth on $[0, 1]$.

**Theorem (Lifson–Jackson formula).** For every finite horizon $T > 0$, as $\varepsilon \downarrow 0$ the process $(X^\varepsilon_t)_{t \in [0, T]}$ converges weakly in $C([0, T], \mathbb{R})$ to $(x_0 + \sqrt{2 D_{\mathrm{eff}}}\, \bar{W}_t)_{t \in [0, T]}$, where $\bar{W}$ is a standard one-dimensional Brownian motion and the homogenized effective diffusivity is

$$
D_{\mathrm{eff}} = \frac{1}{\left(\int_0^1 e^{V(y)}\, dy\right)\left(\int_0^1 e^{-V(y)}\, dy\right)} > 0.
$$

With temperature parameter $\beta > 0$ (rescaling $V \mapsto \beta V$ in $dX^\varepsilon_t = -\varepsilon^{-1} V'(X^\varepsilon_t/\varepsilon)\,dt + \sqrt{2\beta^{-1}}\,dW_t$), the same derivation gives $D_{\mathrm{eff}}(\beta) = \beta^{-1} \bigl(\int_0^1 e^{\beta V(y)}\,dy \int_0^1 e^{-\beta V(y)}\,dy\bigr)^{-1}$, which is the harmonic mean of the Gibbs weight $e^{-\beta V}$ relative to the normalization $\int_0^1 e^{-\beta V}$. Applying Itô's formula to $X^\varepsilon_t + \varepsilon\chi(X^\varepsilon_t/\varepsilon)$ yields the martingale $\sqrt{2}\int_0^t (1 + \chi'(X^\varepsilon_s/\varepsilon))\,dW_s$, whose quadratic variation rate averages to $2 \int_0^1 (1 + \chi'(y))^2\,\mu(dy) = 2 D_{\mathrm{eff}}$.

## Depends on

- [Exact solution of the one-dimensional periodic cell problem](exact-solution-of-the-1d-periodic-cell-problem.md)
- [Periodic diffusive homogenization invariance principle](../fast-slow-averaging-and-homogenization/periodic-diffusive-homogenization-invariance-principle.md)
- [Effective drift and homogenized diffusion tensor](../fast-slow-averaging-and-homogenization/effective-drift-and-homogenized-diffusion-tensor.md)

## Proof depends on

- [Exact solution of the one-dimensional periodic cell problem](exact-solution-of-the-1d-periodic-cell-problem.md)
- [Periodic diffusive homogenization invariance principle](../fast-slow-averaging-and-homogenization/periodic-diffusive-homogenization-invariance-principle.md)
- [Effective drift and homogenized diffusion tensor](../fast-slow-averaging-and-homogenization/effective-drift-and-homogenized-diffusion-tensor.md)

## Sources

- S. Lifson and J. L. Jackson, *On the Self-Diffusion of Ions in a Polyelectrolyte Solution*, J. Chem. Phys. 36 (1962), 2410–2414, [AIP](https://doi.org/10.1063/1.1732899).
- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 13, Section 13.6.1, Eq. (13.6.5), [Springer](https://doi.org/10.1007/978-0-387-73829-1).

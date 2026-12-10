# Rossby geostrophic adjustment and the one-third energy partition

When a resting step discontinuity in free-surface height adjusts on an $f$-plane, potential vorticity conservation fixes a unique geostrophic jet of width equal to the Rossby deformation radius, and exactly one-third of the released potential energy enters geostrophic kinetic energy while two-thirds radiates away in Poincare waves.

Let $g, H, f_0, \rho, \eta_0 > 0$ with $L_d = \sqrt{gH}/f_0 > 0$. Consider $y$-independent solutions of the linearized $f$-plane [rotating shallow-water equations](f-plane-and-beta-plane-shallow-water-equations.md) on $\mathbb{R}$ initialized from rest ($u(x, 0) = v(x, 0) = 0$) with the step height anomaly $\eta(x, 0) = -\eta_0 \operatorname{sgn}(x)$ ($\eta_0$ for $x < 0$ and $-\eta_0$ for $x > 0$).

**PV conservation and adjusted profile.** Linearized [shallow-water potential vorticity](../shallow-water-potential-vorticity/shallow-water-potential-vorticity-conser.md) $q_{\mathrm{lin}} = \partial_x v - (f_0/H)\eta$ is conserved in time, so any steady [geostrophically balanced](../geostrophic-balance/geostrophic-velocity.md) limit $(0, v_\infty(x), \eta_\infty(x))$ with $f_0 v_\infty = g\,\eta_\infty'$ satisfies the screened Helmholtz equation

$$
\frac{d^2 \eta_\infty}{dx^2} - \frac{1}{L_d^2}\eta_\infty = -\frac{1}{L_d^2}\eta(x, 0) = \frac{\eta_0}{L_d^2}\operatorname{sgn}(x),
$$

with continuity of $\eta_\infty$ and $\eta_\infty'$ at $x = 0$ and boundedness as $|x| \to \infty$. Its unique solution is the exponentially trapped geostrophic front and along-front jet

$$
\eta_\infty(x) = -\eta_0 \operatorname{sgn}(x)\!\left(1 - e^{-|x|/L_d}\right), \qquad v_\infty(x) = -\frac{g\eta_0}{f_0 L_d}\,e^{-|x|/L_d}.
$$

**Exact one-third energy partition.** Define the released potential energy $\Delta P$ and final geostrophic kinetic energy $K_\infty$ per unit $y$-length by

$$
\Delta P = \frac{1}{2}\rho g \int_{-\infty}^{\infty} \bigl(\eta(x, 0)^2 - \eta_\infty(x)^2\bigr)\,dx, \qquad K_\infty = \frac{1}{2}\rho H \int_{-\infty}^{\infty} v_\infty(x)^2\,dx.
$$

Direct integration gives

$$
\Delta P = \frac{3}{2}\rho g \eta_0^2 L_d, \qquad K_\infty = \frac{1}{2}\rho g \eta_0^2 L_d, \qquad \frac{K_\infty}{\Delta P} = \frac{1}{3}.
$$

The remaining $\frac{2}{3}\Delta P = \rho g \eta_0^2 L_d$ is carried to infinity by [Poincare inertia-gravity waves](poincare-inertia-gravity-wave-dispersion.md).

## Depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Shallow-water potential vorticity is conserved along a trajectory](../shallow-water-potential-vorticity/shallow-water-potential-vorticity-conser.md)
- [Off the equator, geostrophic balance determines the velocity](../geostrophic-balance/geostrophic-velocity.md)
- [Poincare (inertia-gravity) wave dispersion on an f-plane](poincare-inertia-gravity-wave-dispersion.md)

## Proof depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Shallow-water potential vorticity is conserved along a trajectory](../shallow-water-potential-vorticity/shallow-water-potential-vorticity-conser.md)
- [Off the equator, geostrophic balance determines the velocity](../geostrophic-balance/geostrophic-velocity.md)

## Sources

- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 3.9, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- A. E. Gill, *Atmosphere–Ocean Dynamics*, Academic Press (1982), Section 7.2, [ScienceDirect](https://www.sciencedirect.com/bookseries/international-geophysics/vol/30).

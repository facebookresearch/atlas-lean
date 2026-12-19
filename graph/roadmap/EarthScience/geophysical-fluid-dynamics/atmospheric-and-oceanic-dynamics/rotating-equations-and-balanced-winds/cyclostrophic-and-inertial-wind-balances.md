# Cyclostrophic balance and inertial oscillation circles

Two exact limits of gradient-wind balance: when the Coriolis term is negligible, $V^2/R = -\partial\Phi/\partial n$ gives cyclostrophic flow with lower geopotential toward the center of curvature, in either sense of rotation; when the pressure gradient vanishes, parcels move on inertial circles of radius $V/\lvert f\rvert$ with period $2\pi/\lvert f\rvert$.

Use the natural coordinates of the gradient-wind page ($\mathbf{n} = \mathbf{k}\times\mathbf{t}$, signed curvature radius $R \ne 0$, speed $V > 0$) with steady frictionless flow along streamlines and constant $f$ of either sign.

**Cyclostrophic balance.** If the Coriolis term is omitted (appropriate when $V/(\lvert f\rvert\,\lvert R\rvert) \gg 1$), the balance $V^2/R + \partial\Phi/\partial n = 0$ has a positive solution if and only if $R\,\partial\Phi/\partial n < 0$, and then

$$
V = \sqrt{-R\,\frac{\partial\Phi}{\partial n}}.
$$

In both admissible cases ($R > 0$ with $\partial\Phi/\partial n < 0$, or $R < 0$ with $\partial\Phi/\partial n > 0$) geopotential decreases locally toward the center of curvature. For concentric circular flow with a monotone radial geopotential profile this makes the center a low. The speed does not depend on $f$ and either sense of rotation is possible.

**Inertial circles.** If $\nabla_p\Phi = 0$ along the trajectory and $f \ne 0$, the tangential balance gives constant $V$ and the normal balance $V^2/R + fV = 0$ gives

$$
R = -\frac{V}{f}, \qquad T_{\mathrm{inertial}} = \frac{2\pi\lvert R\rvert}{V} = \frac{2\pi}{\lvert f\rvert}.
$$

Then the velocity direction turns at the rate $-f$ in both hemispheres: clockwise ($R < 0$) for $f > 0$ and counterclockwise for $f < 0$, on a circle of radius $V/\lvert f\rvert$, with period $2\pi/\lvert f\rvert = \pi/(\Omega\lvert\sin\phi\rvert)$, half a pendulum day.

## Depends on

- [Gradient wind balance and the anticyclonic pressure-gradient bound](natural-coordinates-and-gradient-wind-balance.md)

## Proof depends on

- [Gradient wind balance and the anticyclonic pressure-gradient bound](natural-coordinates-and-gradient-wind-balance.md)

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Sections 3.2.3–3.2.4, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)

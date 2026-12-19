# Thin-atmosphere primitive equations and traditional Coriolis approximation

The thin-atmosphere primitive equations are defined as the hydrostatic momentum, mass and energy equations of a shallow rotating spherical-shell atmosphere, in which the radial distance is replaced by the planetary radius and only the local-vertical Coriolis parameter $f = 2\Omega\sin\phi$ is kept.

Let $a > 0$ be the planetary radius, $\Omega > 0$ the rotation rate and $g > 0$ a constant effective gravity (gravitation plus centrifugal, taken radial and uniform). Use longitude $\lambda$, latitude $\phi \in (-\pi/2, \pi/2)$ (the poles are coordinate singularities and are excluded) and height $z \in [0, z_T]$ with $z_T/a \ll 1$. The eastward, northward and upward velocities are $u, v, w$; density $\rho > 0$, pressure $p > 0$ and temperature $T > 0$ obey the dry ideal-gas law $p = \rho R_d T$ with $c_p = c_v + R_d$. The material derivative is

$$
\frac{D}{Dt} = \frac{\partial}{\partial t} + \frac{u}{a\cos\phi}\frac{\partial}{\partial\lambda} + \frac{v}{a}\frac{\partial}{\partial\phi} + w\frac{\partial}{\partial z}.
$$

With $f = 2\Omega\sin\phi$, friction $(F_\lambda, F_\phi)$ per unit mass and diabatic heating $\dot q$ per unit mass, the system is

$$
\begin{aligned}
\frac{Du}{Dt} - \left(f + \frac{u\tan\phi}{a}\right)v &= -\frac{1}{\rho a\cos\phi}\frac{\partial p}{\partial\lambda} + F_\lambda,\\
\frac{Dv}{Dt} + \left(f + \frac{u\tan\phi}{a}\right)u &= -\frac{1}{\rho a}\frac{\partial p}{\partial\phi} + F_\phi,\\
\frac{\partial p}{\partial z} &= -\rho g,\\
\frac{D\rho}{Dt} + \rho\left[\frac{1}{a\cos\phi}\left(\frac{\partial u}{\partial\lambda} + \frac{\partial(v\cos\phi)}{\partial\phi}\right) + \frac{\partial w}{\partial z}\right] &= 0,\\
c_p\frac{DT}{Dt} - \frac{1}{\rho}\frac{Dp}{Dt} &= \dot q.
\end{aligned}
$$

Relative to the full compressible equations in spherical coordinates, three approximations are made together: the **shallow-atmosphere** approximation replaces $r = a + z$ by $a$ in all metric factors; the **traditional** approximation drops the Coriolis terms $2\Omega w\cos\phi$ and $2\Omega u\cos\phi$ from the zonal and vertical equations together with the metric terms $uw/r$, $vw/r$ and $(u^2 + v^2)/r$; and the **hydrostatic** approximation reduces the vertical momentum equation to $\partial p/\partial z = -\rho g$, appropriate when the vertical-to-horizontal aspect ratio of the motion is small.

Dropping these terms as a set keeps the dynamics consistent. The axial angular momentum per unit mass $M = (u + \Omega a\cos\phi)\,a\cos\phi$ obeys $DM/Dt = -\rho^{-1}\partial p/\partial\lambda + a\cos\phi\,F_\lambda$. With $\mathbf{U} = (u, v, w)$, the shallow-sphere divergence of the continuity equation, and $E = \tfrac12(u^2 + v^2) + c_vT + gz$, the frictionless adiabatic equations ($F = 0$, $\dot q = 0$) give the local energy law

$$
\frac{\partial(\rho E)}{\partial t} + \nabla\cdot\left[(\rho E + p)\,\mathbf{U}\right] = 0,
$$

so pressure work can change the energy of a parcel or of a subvolume. The total energy $\int\rho E\,dV$ over the whole atmosphere is conserved when the integrated boundary flux vanishes, for example with periodic longitude, impermeable fixed lower and upper boundaries ($w = 0$ there), and no flux through the polar caps.

## Depends on

- [Off the equator, geostrophic balance determines the velocity](../../geostrophic-balance/geostrophic-velocity.md)
- [Algebraic decomposition of the acceleration in a rotating frame](../../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)

## Proof depends on

None.

## Sources

- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 2.2, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Sections 2.3–2.6, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)

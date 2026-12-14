# Ekman spin-down timescale of a barotropic vortex

In a homogeneous rotating fluid of depth $H$ over a flat no-slip bottom, the bottom Ekman layer pumps fluid at $w_E = \tfrac12\delta_E\zeta_g$ with $\delta_E = \sqrt{2\nu/f}$, squashing the interior columns so that geostrophic vorticity decays exponentially, with spin-down time $\tau_E = H\sqrt{2/(\nu f)}$.

Let $f > 0$ be constant (for $f < 0$, with unchanged east, north, up axes, the results become $\delta_E = \sqrt{2\nu/\lvert f\rvert}$, $w_E = \operatorname{sgn}(f)\,\tfrac12\delta_E\zeta_g$ and $\tau_E = H\sqrt{2/(\nu\lvert f\rvert)}$), $H > 0$, and $\nu > 0$ a constant eddy viscosity with $\mathrm{Ek} = \nu/(fH^2) \ll 1$, so that $\delta_E = \sqrt{2\nu/f} \ll H$. Consider a homogeneous incompressible fluid on an $f$-plane between a flat no-slip bottom at $z = 0$ and a flat stress-free rigid lid at $z = H$, at Rossby number small enough to linearize. Assume:

**Interior.** Above the bottom layer the flow is geostrophic and independent of $z$, with velocity $(u_g, v_g)$ and relative vorticity $\zeta_g = \partial_xv_g - \partial_yu_g$, and it obeys the linear vorticity equation $\partial\zeta_g/\partial t = f\,\partial w/\partial z$ with $w = 0$ at the lid.

**Bottom layer.** Within $z \lesssim \delta_E$ the flow is in steady Ekman balance $-f(v - v_g) = \nu u_{zz}$, $f(u - u_g) = \nu v_{zz}$, with $u = v = 0$ at $z = 0$, approach to $(u_g, v_g)$ as $z/\delta_E \to \infty$, and $(u_g, v_g)$ varying horizontally on scales much larger than $\delta_E$.

Then the bottom layer gives the Ekman pumping velocity $w_E = \tfrac12\delta_E\zeta_g$ at its top, and, neglecting $\delta_E$ against $H$,

$$
\frac{\partial\zeta_g}{\partial t} = -\frac{f}{H}w_E = -\frac{\zeta_g}{\tau_E}, \qquad \zeta_g(t) = \zeta_g(0)\,e^{-t/\tau_E}, \qquad \tau_E = \frac{2H}{f\delta_E} = H\sqrt{\frac{2}{\nu f}} = \sqrt2\,\mathrm{Ek}^{-1/2}f^{-1}.
$$

The spin-down time lies between the rotation time and the viscous diffusion time, $f^{-1} \ll \tau_E \ll H^2/\nu = \mathrm{Ek}^{-1}f^{-1}$. With a no-slip Ekman layer at both lid and bottom, $\tau_E$ is halved. For example, $\nu = 10\ \mathrm{m^2\,s^{-1}}$, $f = 10^{-4}\ \mathrm{s^{-1}}$ and $H = 10\ \mathrm{km}$ give $\tau_E \approx 4.5\times10^5\ \mathrm{s} \approx 5$ days.

## Depends on

- [The Ekman spiral solves the Ekman balance when 2νa² = f](../../ekman-spiral/ekman-spiral-ode.md)
- [Rossby, Froude, Burger, and Ekman dimensionless numbers](../rotating-equations-and-balanced-winds/rossby-froude-burger-and-ekman-numbers.md)

## Proof depends on

- [The Ekman spiral solves the Ekman balance when 2νa² = f](../../ekman-spiral/ekman-spiral-ode.md)
- [Off the equator, geostrophic balance determines the velocity](../../geostrophic-balance/geostrophic-velocity.md)

## Expansion

The deficit $W(z) = (u - u_g) + i(v - v_g)$ solves $d^2W/dz^2 = (if/\nu)W$, equivalently $d^2W/ds^2 = 2iW$ with $s = z/\delta_E$, and the decaying solution with the no-slip condition is $u - u_g = -e^{-s}(u_g\cos s + v_g\sin s)$, $v - v_g = e^{-s}(u_g\sin s - v_g\cos s)$, built from the Ekman spiral components with $a = 1/\delta_E$. Integrating, the ageostrophic transport is $\tfrac12\delta_E(-u_g - v_g, u_g - v_g)$, whose horizontal divergence is $-\tfrac12\delta_E\zeta_g$ because the geostrophic flow is nondivergent; continuity then gives $w_E = \tfrac12\delta_E\zeta_g$. Integrating the interior vorticity equation over the depth gives the decay law.

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 8.4, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 2.10, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)

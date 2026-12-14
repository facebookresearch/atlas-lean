# Traditional quasi-geostrophic omega equation

With constant static stability on a beta-plane, eliminating the geopotential tendency between the quasi-geostrophic vorticity and thermodynamic equations yields a diagnostic elliptic equation for $\omega = Dp/Dt$, forced by the vertical derivative of absolute-vorticity advection and the Laplacian of temperature advection.

Use the setting and notation $A_v$, $A_T$ of the [height-tendency equation](quasi-geostrophic-geopotential-height-tendency-equation.md) with constant $\sigma > 0$, $f = f_0 + \beta y$, $f_0 \ne 0$, $\Phi \in C^4$ and $\omega \in C^2$. Then

$$
\sigma\nabla^2\omega + f_0^2\frac{\partial^2\omega}{\partial p^2} = F, \qquad F = -f_0\frac{\partial A_v}{\partial p} - \frac{R_d}{p}\nabla^2A_T.
$$

The operator on the left is elliptic with positive coefficients. On a horizontally periodic domain with $\omega = 0$ at $p = p_s$ and $p = p_T$, the solution is unique; without lateral periodicity or lateral boundary conditions the top and bottom data do not determine $\omega$, since for example $e^{\lvert f_0\rvert mx/\sqrt\sigma}\sin(m(p - p_T))$ with $m = \pi/(p_s - p_T)$ solves the homogeneous problem.

If $\omega$ and $F$ are both proportional to a single mode $\sin(kx)\sin(ly)\sin(m(p - p_T))$ with $m(p_s - p_T)/\pi$ a positive integer, then $\omega = -F/(\sigma(k^2 + l^2) + f_0^2m^2)$, so ascent ($\omega < 0$) occurs exactly where $F > 0$. The two forcing terms can oppose each other; neither alone fixes the sign of $\omega$.

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](../../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)
- [Quasi-geostrophic geopotential height-tendency equation](quasi-geostrophic-geopotential-height-tendency-equation.md)

## Proof depends on

- [Quasi-geostrophic geopotential height-tendency equation](quasi-geostrophic-geopotential-height-tendency-equation.md)

## Expansion

Apply $\partial_p$ to $f_0$ times the vorticity equation of the tendency page and $\nabla^2$ to $\sigma\omega = -\partial_p\chi - (R_d/p)A_T$, using $\partial_t\zeta_g = f_0^{-1}\nabla^2\chi$; adding the results removes $\nabla^2\partial_p\chi$. Uniqueness on the periodic domain follows by multiplying the homogeneous equation by $\omega$ and integrating by parts.

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 6.7, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
- J. E. Martin, Mid-Latitude Atmospheric Dynamics: A First Course, Wiley (2006), Section 6.3

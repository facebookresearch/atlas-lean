# Quasi-geostrophic geopotential height-tendency equation

Eliminating vertical motion between the quasi-geostrophic vorticity and thermodynamic equations yields a linear elliptic equation for the geopotential tendency $\chi = \partial\Phi/\partial t$, forced by geostrophic advection of absolute vorticity and by the vertical derivative of weighted geostrophic temperature advection.

In isobaric coordinates on a beta-plane $f = f_0 + \beta y$ with $f_0 \ne 0$, fix pressures $0 < p_T < p_s$ and let the static stability $\sigma(p) = -(R_dT_0/p)\,d\ln\theta_0/dp$ of a reference profile be $C^1$ and strictly positive on $[p_T, p_s]$. Let $\Phi$ be $C^3$, $\mathbf{v}_g = f_0^{-1}\mathbf{k}\times\nabla\Phi$ and $\zeta_g = f_0^{-1}\nabla^2\Phi$, where $\nabla$ is the horizontal gradient at fixed $p$, and $T = -(p/R_d)\partial\Phi/\partial p$. Assume the adiabatic frictionless quasi-geostrophic system

$$
\frac{\partial\zeta_g}{\partial t} = -\mathbf{v}_g\cdot\nabla(\zeta_g + f) + f_0\frac{\partial\omega}{\partial p}, \qquad \frac{\partial}{\partial t}\left(-\frac{\partial\Phi}{\partial p}\right) = -\mathbf{v}_g\cdot\nabla\left(-\frac{\partial\Phi}{\partial p}\right) + \sigma\omega.
$$

Write $A_v = -\mathbf{v}_g\cdot\nabla(\zeta_g + f)$ and $A_T = -\mathbf{v}_g\cdot\nabla T$ for the geostrophic vorticity and temperature advection. Then $\chi = \partial\Phi/\partial t$ satisfies

$$
\nabla^2\chi + \frac{\partial}{\partial p}\left(\frac{f_0^2}{\sigma}\frac{\partial\chi}{\partial p}\right) = f_0A_v - \frac{\partial}{\partial p}\left(\frac{f_0^2}{\sigma}\,\frac{R_d}{p}\,A_T\right).
$$

The operator on the left is elliptic because $f_0^2/\sigma > 0$. Where $\omega = 0$ at $p = p_s$ and $p = p_T$, the thermodynamic equation supplies the Neumann conditions $\partial\chi/\partial p = -(R_d/p)A_T$ there. On a horizontally periodic domain (connected), a solution of this Neumann problem, when one exists (the forcing and boundary data then satisfy the integral compatibility condition), is unique up to an additive constant. The height-coordinate Boussinesq counterpart of this system is the [continuous quasi-geostrophic potential vorticity equation](../../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md).

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](../../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)
- [Isobaric pressure-coordinate primitive equations](../rotating-equations-and-balanced-winds/isobaric-pressure-coordinate-equations.md)

## Proof depends on

- [Isobaric pressure-coordinate primitive equations](../rotating-equations-and-balanced-winds/isobaric-pressure-coordinate-equations.md)

## Expansion

Since $\zeta_g = f_0^{-1}\nabla^2\Phi$, the vorticity equation reads $f_0^{-1}\nabla^2\chi = A_v + f_0\partial_p\omega$. The thermodynamic equation gives $\omega = \sigma^{-1}[-\partial_p\chi - (R_d/p)A_T]$, using $\mathbf{v}_g\cdot\nabla(-\partial_p\Phi) = -(R_d/p)A_T$; substituting into $f_0\partial_p\omega$ and multiplying by $f_0$ eliminates $\omega$.

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 6.7, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
- J. E. Martin, Mid-Latitude Atmospheric Dynamics: A First Course, Wiley (2006), Section 8.3

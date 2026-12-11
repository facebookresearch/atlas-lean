# Continuous three-dimensional quasi-geostrophic potential vorticity equation

The continuous Boussinesq quasi-geostrophic potential vorticity equation governs slowly evolving, small-Rossby-number stratified rotating flows on a $\beta$-plane through material advection of a single elliptic functional of the geostrophic streamfunction.

Let $f_0 \in \mathbb{R} \setminus \{0\}$, $\beta \in \mathbb{R}$, $H > 0$, and let $N \in C^1([0, H])$ be a strictly positive background [buoyancy frequency](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-from-gradient.md) profile. For a $C^3$ geostrophic streamfunction $\psi(x, y, z, t)$ defining horizontal [geostrophic velocity](../geostrophic-balance/geostrophic-velocity.md) $(u_g, v_g) = (-\partial_y \psi, \partial_x \psi)$ and [thermal-wind](../thermal-wind-balance/thermal-wind-of-hydrostatic.md) buoyancy $b = f_0 \partial_z \psi$, the **three-dimensional quasi-geostrophic potential vorticity (QGPV)** is

$$
q = \nabla_h^2 \psi + \frac{\partial}{\partial z}\!\left(\frac{f_0^2}{N(z)^2}\frac{\partial\psi}{\partial z}\right) + \beta y,
$$

where $\nabla_h^2 = \partial_x^2 + \partial_y^2$. The **inviscid adiabatic Boussinesq QGPV system** on a horizontal domain with flat rigid lids at $z = 0$ and $z = H$ consists of interior potential-vorticity advection together with horizontal buoyancy advection on both boundaries:

$$
\frac{\partial q}{\partial t} + J(\psi, q) = 0 \quad (0 < z < H), \qquad \frac{\partial}{\partial t}\!\left(\frac{\partial\psi}{\partial z}\right) + J\!\left(\psi, \frac{\partial\psi}{\partial z}\right) = 0 \quad (z \in \{0, H\}),
$$

where $J(a, b) = \partial_x a\,\partial_y b - \partial_y a\,\partial_x b$ is the horizontal [Jacobian](../quasigeostrophic-energy-and-enstrophy/jacobian-antisymm-self.md).

## Depends on

- [Ertel's potential vorticity theorem](ertel-potential-vorticity-conservation.md)
- [Off the equator, geostrophic balance determines the velocity](../geostrophic-balance/geostrophic-velocity.md)
- [Thermal wind from hydrostatic and geostrophic balance](../thermal-wind-balance/thermal-wind-of-hydrostatic.md)
- [Buoyancy frequency of a linear profile and its stability signs](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-from-gradient.md)
- [The Jacobian is antisymmetric and vanishes on the diagonal](../quasigeostrophic-energy-and-enstrophy/jacobian-antisymm-self.md)

## Proof depends on

None.

## Sources

- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 5.4, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 6.5, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
- J. R. Holton and G. J. Hakim, *An Introduction to Dynamic Meteorology*, 5th ed., Academic Press (2013), Section 6.3, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8).

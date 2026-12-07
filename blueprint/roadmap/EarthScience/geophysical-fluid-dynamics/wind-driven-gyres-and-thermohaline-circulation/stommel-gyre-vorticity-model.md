# Stommel barotropic wind-driven gyre equation

Stommel's gyre equation augments interior Sverdrup vorticity balance with linear bottom Rayleigh friction on a closed rectangular $\beta$-plane ocean basin, permitting closed wind-driven circulation satisfying impermeable boundary conditions on all four walls.

Let $L_x, L_y, H, \rho_0, \beta, r > 0$ denote the zonal and meridional basin extents, constant ocean depth, reference seawater density, meridional Coriolis gradient $\beta = df/dy$, and linear bottom-drag coefficient (parameterizing [Ekman boundary-layer dissipation](../ekman-spiral/ekman-spiral-ode.md)), and let $\boldsymbol{\tau}(x, y) = (\tau^x, \tau^y)$ be a smooth surface wind-stress field whose curl drives [Ekman pumping](../ekman-transport-and-ekman-pumping/ekman-pumping-divergence.md).

For a depth-integrated transport streamfunction $\psi \in C^2([0, L_x] \times [0, L_y])$ (so that horizontal volume transport is $(-\partial_y \psi, \partial_x \psi)$), the **Stommel barotropic gyre equation** is the linear advection–diffusion elliptic equation

$$
r\,\nabla^2 \psi + \beta\,\frac{\partial\psi}{\partial x} = \frac{1}{\rho_0}\left(\frac{\partial\tau^y}{\partial x} - \frac{\partial\tau^x}{\partial y}\right) \qquad \text{on } (0, L_x) \times (0, L_y),
$$

with homogeneous Dirichlet boundary condition $\psi = 0$ on the basin boundary. In the inviscid limit $r \to 0^+$, the interior balance reduces to [Sverdrup transport](../sverdrup-balance/sverdrup-transport.md),

$$
\beta\,\frac{\partial\psi}{\partial x} = \frac{1}{\rho_0}(\nabla \times \boldsymbol{\tau})_z,
$$

which cannot simultaneously satisfy $\psi = 0$ on both eastern and western walls unless the zonal integral $\int_0^{L_x} (\nabla \times \boldsymbol{\tau})_z\,dx$ vanishes at every latitude $y$.

## Depends on

- [Sverdrup balance gives the meridional transport](../sverdrup-balance/sverdrup-transport.md)
- [Divergence of Ekman transport is the stress curl over ρ₀ f](../ekman-transport-and-ekman-pumping/ekman-pumping-divergence.md)
- [The Ekman spiral solves the Ekman balance when 2νa² = f](../ekman-spiral/ekman-spiral-ode.md)

## Proof depends on

None.

## Sources

- H. Stommel, *The westward intensification of wind-driven ocean currents*, Trans. AGU 29(2) (1948), 202–206, [DOI:10.1029/TR029i002p00202](https://doi.org/10.1029/TR029i002p00202).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 19.1, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 5.5, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).

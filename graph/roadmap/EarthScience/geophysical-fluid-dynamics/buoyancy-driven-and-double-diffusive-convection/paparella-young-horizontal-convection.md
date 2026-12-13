# Paparella–Young bound on horizontal convection dissipation

A Boussinesq fluid whose buoyancy is forced only at its upper surface has mean kinetic-energy dissipation bounded by the buoyancy diffusivity times the imposed surface buoyancy contrast divided by the fluid depth, so the dissipation vanishes as the diffusivity tends to zero.

Let $\mathcal{D} = \{(x, y, z) : (x, y) \in \Sigma,\ -H < z < 0\}$ with $\Sigma \subset \mathbb{R}^2$ bounded (or periodic) and depth $H > 0$, and consider the three-dimensional Boussinesq equations with kinematic viscosity $\nu > 0$ and buoyancy diffusivity $\kappa > 0$:

$$
\begin{aligned}
\partial_t\mathbf{u} + \mathbf{u} \cdot \nabla\mathbf{u} + \nabla p &= b\,\hat{\mathbf{z}} + \nu\nabla^2\mathbf{u}, \qquad \nabla \cdot \mathbf{u} = 0, \\
\partial_t b + \mathbf{u} \cdot \nabla b &= \kappa\nabla^2 b,
\end{aligned}
$$

where $b$ is buoyancy. Assume no normal flow on $\partial\mathcal{D}$ with no-slip walls (or flat stress-free walls), insulating side and bottom boundaries ($\partial_n b = 0$), and prescribed continuous surface buoyancy $b(x, y, 0, t) = b_s(x, y)$ with contrast $\Delta b = \max b_s - \min b_s$. For any sufficiently regular solution whose volume- and long-time averages $\langle \cdot \rangle$ exist, the mean kinetic-energy dissipation rate $\varepsilon = \nu\langle |\nabla\mathbf{u}|^2 \rangle$ satisfies

$$
\varepsilon = \langle w b \rangle \le \frac{\kappa\,\Delta b}{H}.
$$

Consequently, with $\nu$ and $b_s$ fixed, $\varepsilon \to 0$ as $\kappa \to 0$; and if the Prandtl number $\nu/\kappa$ is held fixed as $\nu, \kappa \to 0$, then $\langle |\nabla\mathbf{u}|^2 \rangle \le (\kappa/\nu)\,\Delta b / H$ stays bounded and $\varepsilon \to 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Paparella and W. R. Young, *Horizontal convection is non-turbulent*, J. Fluid Mech. 466 (2002), 205–214, Section 2, eq. (2.11), pp. 206–209, [DOI:10.1017/s0022112002001313](https://doi.org/10.1017/s0022112002001313).
- G. O. Hughes and R. W. Griffiths, *Horizontal convection*, Annu. Rev. Fluid Mech. 40 (2008), 185–208, Section 2, [DOI:10.1146/annurev.fluid.40.111406.102148](https://doi.org/10.1146/annurev.fluid.40.111406.102148).

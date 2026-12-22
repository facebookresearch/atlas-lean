# Paparella–Young bound on horizontal convection dissipation

Paparella and Young (2002) state that a Boussinesq fluid whose buoyancy is forced only at its upper surface has mean kinetic-energy dissipation bounded by the buoyancy diffusivity times the imposed surface buoyancy contrast divided by the fluid depth, so the dissipation vanishes as the diffusivity tends to zero.

Let $\mathcal{D} = (0, L_x) \times (0, L_y) \times (-H, 0)$ with $L_x, L_y, H > 0$, and consider the three-dimensional Boussinesq equations with kinematic viscosity $\nu > 0$ and buoyancy diffusivity $\kappa > 0$:

$$
\begin{aligned}
\partial_t\mathbf{u} + \mathbf{u} \cdot \nabla\mathbf{u} + \nabla p &= b\,\hat{\mathbf{z}} + \nu\nabla^2\mathbf{u}, \qquad \nabla \cdot \mathbf{u} = 0, \\
\partial_t b + \mathbf{u} \cdot \nabla b &= \kappa\nabla^2 b,
\end{aligned}
$$

where $b$ is buoyancy and $\mathbf{u} = (u, v, w)$. Assume no-slip walls ($\mathbf{u} = \mathbf{0}$ on all six faces of $\overline{\mathcal{D}}$), insulating side and bottom boundaries ($\partial_n b = 0$), and prescribed continuous surface buoyancy $b(x, y, 0, t) = b_s(x, y)$ with $b_{\min} = \min b_s$, $b_{\max} = \max b_s$ and contrast $\Delta b = b_{\max} - b_{\min}$. Consider a solution whose components are jointly $C^2$ and bounded for $t \ge 0$, with initial buoyancy between $b_{\min}$ and $b_{\max}$, and whose volume and long-time averages $\langle |\nabla\mathbf{u}|^2 \rangle$ and $\langle w b \rangle$ exist. Paparella and Young (2002, Section 2, eq. (2.11), pp. 206–209) and Hughes and Griffiths (2008, Section 2) state that the mean kinetic-energy dissipation rate $\varepsilon = \nu\langle |\nabla\mathbf{u}|^2 \rangle$ satisfies

$$
\varepsilon = \langle w b \rangle \le \frac{\kappa\,\Delta b}{H}.
$$

They state the consequences that, with $\nu$ and $b_s$ fixed, $\varepsilon \to 0$ as $\kappa \to 0$; and if the Prandtl number $\nu/\kappa$ is held fixed as $\nu, \kappa \to 0$, then $\langle |\nabla\mathbf{u}|^2 \rangle \le (\kappa/\nu)\,\Delta b / H$ stays bounded and $\varepsilon \to 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Paparella and W. R. Young, *Horizontal convection is non-turbulent*, J. Fluid Mech. 466 (2002), 205–214, [DOI:10.1017/s0022112002001313](https://doi.org/10.1017/s0022112002001313), Section 2, eq. (2.11), pp. 206–209 (not read; unverified).
- G. O. Hughes and R. W. Griffiths, *Horizontal convection*, Annu. Rev. Fluid Mech. 40 (2008), 185–208, [DOI:10.1146/annurev.fluid.40.111406.102148](https://doi.org/10.1146/annurev.fluid.40.111406.102148), Section 2 (not read; unverified).

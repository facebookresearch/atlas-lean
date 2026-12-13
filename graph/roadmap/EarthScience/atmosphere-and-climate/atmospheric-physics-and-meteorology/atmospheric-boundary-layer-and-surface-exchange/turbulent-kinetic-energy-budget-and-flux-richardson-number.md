# Boundary-layer turbulent kinetic energy budget and flux Richardson criterion

**Theorem.** In a horizontally homogeneous Boussinesq boundary layer, turbulent kinetic energy changes by shear and buoyancy production minus transport divergence (turbulent, pressure and viscous) and dissipation $\epsilon$; steady turbulence with zero total transport divergence, positive shear production and $\epsilon > 0$ has $\mathrm{Ri}_f < 1$.

**Setting.** Let the flow obey the incompressible Boussinesq equations with constant reference density $\rho_0 > 0$, reference virtual potential temperature $\theta_{v0} > 0$, gravity $g > 0$ and kinematic viscosity $\nu > 0$. Decompose every field into an ensemble mean and a fluctuation, $u = \bar{u} + u'$, and assume horizontal homogeneity of all mean statistics with mean vertical velocity $\bar{w} = 0$, so the means $\bar{u}(z, t)$, $\bar{v}(z, t)$ depend only on height and time. Let $k_{\mathrm{inst}} = \tfrac12\|\mathbf{u}'\|^2 = \tfrac12(u'^2 + v'^2 + w'^2)$, half the squared norm of the fluctuation velocity vector $\mathbf{u}' = (u', v', w')$, be the instantaneous fluctuation kinetic energy and $\bar{e} = \overline{k_{\mathrm{inst}}}$ the turbulent kinetic energy per unit mass.

**Budget.** Subtracting the [ensemble-averaged momentum equation](../../../../Physics/fluid-mechanics/ensemble-averaged-momentum-the-exact-mean-moment/mean-momentum.md) from the full momentum equation, multiplying by $u_i'$ and averaging, with $\nu\,\overline{u_i'\nabla^2 u_i'} = \nu\,\partial_z^2\bar{e} - \epsilon$, gives

$$
\frac{\partial\bar{e}}{\partial t} = \underbrace{-\overline{u'w'}\,\frac{\partial\bar{u}}{\partial z} - \overline{v'w'}\,\frac{\partial\bar{v}}{\partial z}}_{P_s} + \underbrace{\frac{g}{\theta_{v0}}\,\overline{w'\theta_v'}}_{B} - \frac{\partial}{\partial z}\left(\overline{w' k_{\mathrm{inst}}} + \frac{\overline{w'p'}}{\rho_0} - \nu\frac{\partial\bar{e}}{\partial z}\right) - \epsilon,
$$

where $P_s$ is the [shear production](../../../../Physics/fluid-mechanics/ensemble-averaged-momentum-the-exact-mean-moment/mean-flow-extraction.md) $-R_{ij}S_{ij}$ in this geometry, $B$ is buoyancy production (the turbulent counterpart of the [parcel buoyancy](../../static-stability-of-a-dry-atmosphere/static-stability-oscillator.md) force), and $\epsilon = \nu\,\overline{(\partial u_i'/\partial x_j)(\partial u_i'/\partial x_j)} \ge 0$ is the viscous dissipation.

**Flux Richardson criterion.** Where $P_s \ne 0$ define $\mathrm{Ri}_f = -B/P_s$. Suppose the turbulence is stationary ($\partial\bar{e}/\partial t = 0$), the total transport flux in parentheses has zero divergence, $P_s > 0$ and $\epsilon > 0$. Then $\epsilon = P_s + B = P_s(1 - \mathrm{Ri}_f)$, so

$$
\mathrm{Ri}_f = 1 - \frac{\epsilon}{P_s} < 1 .
$$

If the buoyancy flux is negative, $B < 0$, this gives $0 < \mathrm{Ri}_f < 1$: buoyancy consumes only part of the shear production. If $B > 0$, then $\mathrm{Ri}_f < 0$. These signs follow from the buoyancy flux itself; relating them to the mean stratification needs a down-gradient closure.

## Depends on

- [Acceleration of a displaced parcel is minus N² times its displacement](../../static-stability-of-a-dry-atmosphere/static-stability-oscillator.md)
- [Exact ensemble-averaged momentum equation](../../../../Physics/fluid-mechanics/ensemble-averaged-momentum-the-exact-mean-moment/mean-momentum.md)
- [Production of turbulent kinetic energy](../../../../Physics/fluid-mechanics/ensemble-averaged-momentum-the-exact-mean-moment/mean-flow-extraction.md)

## Proof depends on

- [Exact ensemble-averaged momentum equation](../../../../Physics/fluid-mechanics/ensemble-averaged-momentum-the-exact-mean-moment/mean-momentum.md)
- [Production of turbulent kinetic energy](../../../../Physics/fluid-mechanics/ensemble-averaged-momentum-the-exact-mean-moment/mean-flow-extraction.md)

## Sources

- R. B. Stull, An Introduction to Boundary Layer Meteorology, Kluwer Academic Publishers (1988), Chapter 5, [DOI:10.1007/978-94-009-3027-8](https://doi.org/10.1007/978-94-009-3027-8)
- J. R. Garratt, The Atmospheric Boundary Layer, Cambridge University Press (1992), Section 2.5

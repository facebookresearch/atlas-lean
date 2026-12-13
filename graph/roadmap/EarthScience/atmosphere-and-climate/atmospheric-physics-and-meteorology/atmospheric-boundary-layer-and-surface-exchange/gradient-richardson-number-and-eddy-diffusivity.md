# Gradient Richardson number and eddy-diffusivity Prandtl relation

The gradient Richardson number is defined as $\mathrm{Ri}_g = N^2/((\partial\bar{u}/\partial z)^2 + (\partial\bar{v}/\partial z)^2)$, and with eddy diffusivities for momentum and heat the flux and gradient Richardson numbers are related by $\mathrm{Ri}_f = \mathrm{Ri}_g/\mathrm{Pr}_t$, where $\mathrm{Pr}_t = K_m/K_h$.

**Gradient Richardson number.** In the horizontally homogeneous setting of the [turbulent kinetic energy budget](turbulent-kinetic-energy-budget-and-flux-richardson-number.md), with mean wind $(\bar{u}(z), \bar{v}(z))$ and mean virtual potential temperature $\bar{\theta}_v(z)$, define the squared buoyancy frequency and squared shear

$$
N^2 = \frac{g}{\theta_{v0}}\,\frac{\partial\bar{\theta}_v}{\partial z}, \qquad \mathcal{S}^2 = \left(\frac{\partial\bar{u}}{\partial z}\right)^2 + \left(\frac{\partial\bar{v}}{\partial z}\right)^2,
$$

and, where $\mathcal{S}^2 > 0$, the gradient Richardson number $\mathrm{Ri}_g = N^2/\mathcal{S}^2$. Its sign is that of the static stability.

**Eddy diffusivities.** First-order (K-theory) closure is defined by

$$
\overline{u'w'} = -K_m\frac{\partial\bar{u}}{\partial z}, \qquad \overline{v'w'} = -K_m\frac{\partial\bar{v}}{\partial z}, \qquad \overline{w'\theta_v'} = -K_h\frac{\partial\bar{\theta}_v}{\partial z},
$$

with eddy viscosity $K_m > 0$ and eddy diffusivity for heat $K_h > 0$, which make the [Reynolds stress](../../../../Physics/fluid-mechanics/ensemble-averaged-momentum-the-exact-mean-moment/reynolds-stress.md) and heat flux proportional to the mean gradients. The turbulent Prandtl number is defined as $\mathrm{Pr}_t = K_m/K_h$.

**Relation.** Under this closure the shear production is $P_s = K_m\mathcal{S}^2$ and the buoyancy production is $B = (g/\theta_{v0})\,\overline{w'\theta_v'} = -K_h N^2$. Where $\mathcal{S}^2 > 0$ the flux Richardson number $\mathrm{Ri}_f = -B/P_s$ is therefore

$$
\mathrm{Ri}_f = \frac{K_h N^2}{K_m\mathcal{S}^2} = \frac{\mathrm{Ri}_g}{\mathrm{Pr}_t} .
$$

This identity needs no stationarity. At a stationary point where the total turbulent, pressure and viscous transport divergence vanishes and the dissipation is positive, $\epsilon > 0$, the budget criterion $\mathrm{Ri}_f < 1$ (shear production being positive since $K_m > 0$ and $\mathcal{S}^2 > 0$) gives $\mathrm{Ri}_g < \mathrm{Pr}_t$. Without those conditions transport can sustain turbulence at larger $\mathrm{Ri}_f$.

## Depends on

- [Boundary-layer turbulent kinetic energy budget and flux Richardson criterion](turbulent-kinetic-energy-budget-and-flux-richardson-number.md)
- [Reynolds stress](../../../../Physics/fluid-mechanics/ensemble-averaged-momentum-the-exact-mean-moment/reynolds-stress.md)

## Proof depends on

- [Boundary-layer turbulent kinetic energy budget and flux Richardson criterion](turbulent-kinetic-energy-budget-and-flux-richardson-number.md)

## Sources

- R. B. Stull, An Introduction to Boundary Layer Meteorology, Kluwer Academic Publishers (1988), Sections 5.6.1–5.6.2, [DOI:10.1007/978-94-009-3027-8](https://doi.org/10.1007/978-94-009-3027-8)

# Monin–Obukhov similarity theory and the Obukhov length

The inverse Obukhov length is defined as $L^{-1} = -\kappa g\,\overline{w'\theta_v'}_0/(u_\ast^3\theta_{v0})$, zero in neutral conditions, and Monin–Obukhov similarity posits that dimensionless surface-layer gradients are universal functions $\phi_m$, $\phi_h$ of $\zeta = z L^{-1}$.

**Obukhov length.** In a horizontally homogeneous, stationary surface layer let $u_\ast > 0$ be the friction velocity, $\overline{w'\theta_v'}_0$ the surface kinematic buoyancy flux, $\theta_{v0} > 0$ a reference virtual potential temperature, $g > 0$, and $\kappa > 0$ the von Kármán constant. Define

$$
L^{-1} = -\frac{\kappa\,g\,\overline{w'\theta_v'}_0}{u_\ast^3\,\theta_{v0}},
$$

with $L^{-1} = 0$ in the neutral case, and the Obukhov length $L = 1/L^{-1}$ when $L^{-1} \ne 0$. $L > 0$ for stable (downward heat flux) and $L < 0$ for unstable conditions; $|L|$ is the scale of height above which buoyancy production of turbulent kinetic energy rivals shear production. The stability parameter is $\zeta = z L^{-1}$, with $z$ measured above the displacement height.

**Similarity functions.** With temperature scale $\theta_\ast = -\overline{w'\theta'}_0/u_\ast$, Monin–Obukhov similarity theory is the hypothesis that

$$
\frac{\partial\bar{u}}{\partial z} = \frac{u_\ast}{\kappa z}\,\phi_m(\zeta), \qquad \frac{\partial\bar{\theta}}{\partial z} = \frac{\theta_\ast}{\kappa z}\,\phi_h(\zeta),
$$

for universal functions with $\phi_m(0) = 1$, matching the [neutral logarithmic profile](neutral-logarithmic-wind-profile-and-roughness-length.md); written unnormalized, the scalar law stays meaningful in the neutral limit $\theta_\ast = 0$. Widely used empirical forms (Businger–Dyer) are $\phi_m = \phi_h = 1 + 5\zeta$ for $0 \le \zeta \le 1$, and $\phi_m = (1 - 16\zeta)^{-1/4}$, $\phi_h = (1 - 16\zeta)^{-1/2}$ for $\zeta < 0$. If the momentum and buoyancy fluxes at height $z$ equal their surface values, the wind is aligned with the stress and $\phi_m(\zeta) > 0$, so that shear production is nonzero, the [flux Richardson number](turbulent-kinetic-energy-budget-and-flux-richardson-number.md) is $\mathrm{Ri}_f = \zeta/\phi_m(\zeta)$.

**Integrated profile.** Let $z_0 > 0$ be the roughness length, let $\phi_m$ be continuous on the closed interval between $z_0 L^{-1}$ and $z L^{-1}$ and on the segment from $0$, with $(1 - \phi_m(x))/x$ integrable near $0$, and define $\psi_m(\zeta) = \int_0^\zeta (1 - \phi_m(x))\,x^{-1}\,dx$. The diabatic wind profile is defined as

$$
\bar{u}(z) = \frac{u_\ast}{\kappa}\left[\ln\frac{z}{z_0} - \psi_m(z L^{-1}) + \psi_m(z_0 L^{-1})\right], \qquad z \ge z_0,
$$

the solution of the $\phi_m$ relation with $\bar{u}(z_0) = 0$; differentiating returns $(u_\ast/(\kappa z))\,\phi_m(z L^{-1})$. For the stable linear form, $\psi_m(\zeta) = -5\zeta$, giving the log-linear profile.

## Depends on

- [Boundary-layer turbulent kinetic energy budget and flux Richardson criterion](turbulent-kinetic-energy-budget-and-flux-richardson-number.md)
- [Neutral logarithmic wind profile and aerodynamic roughness length](neutral-logarithmic-wind-profile-and-roughness-length.md)

## Proof depends on

- [Neutral logarithmic wind profile and aerodynamic roughness length](neutral-logarithmic-wind-profile-and-roughness-length.md)

## Sources

- A. S. Monin and A. M. Obukhov, Basic laws of turbulent mixing in the surface layer of the atmosphere, Tr. Geofiz. Inst. Akad. Nauk SSSR 24 (1954), 163–187
- T. Foken, 50 Years of the Monin–Obukhov Similarity Theory, Boundary-Layer Meteorol. 119 (2006), 431–447, [DOI:10.1007/s10546-006-9048-6](https://doi.org/10.1007/s10546-006-9048-6)

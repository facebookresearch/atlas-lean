# Surface energy balance and Bowen ratio flux partitioning

**Theorem.** If the surface energy balance $R_n - G = H + \lambda E$ holds and the Bowen ratio $B = H/(\lambda E)$ is not $-1$, the available energy splits as $\lambda E = (R_n - G)/(1 + B)$ and $H = B(R_n - G)/(1 + B)$; with equal eddy diffusivities $B = (c_p/L_v)\,\partial_z\bar{\theta}/\partial_z\bar{q}$.

**Setting.** At a surface, let $R_n$ be the net radiation (positive toward the surface), $G$ the ground heat flux (positive into the ground), $H$ the sensible heat flux and $\lambda E$ the latent heat flux (both positive upward), in $\mathrm{W\,m^{-2}}$, where $\lambda = L_v > 0$ is the latent heat of vaporization and $E$ the water-vapor mass flux. Assume no storage in a canopy layer and no other energy sinks, so

$$
R_n - G = H + \lambda E .
$$

**Partition.** Assume $\lambda E \ne 0$ and define $B = H/(\lambda E)$. Then $R_n - G = (1 + B)\lambda E$. If $B \ne -1$,

$$
\lambda E = \frac{R_n - G}{1 + B}, \qquad H = \frac{B\,(R_n - G)}{1 + B} .
$$

If $B = -1$ the balance forces $R_n - G = 0$ and the fluxes are not determined by $B$. The corresponding evaporation rate as a depth of water per unit time is $\lambda E/(\rho_w L_v)$, the [latent heat flux conversion](../../../hydrology-and-surface-processes/part-01/latent-heat-flux-and-evaporation/evaporation-rate.md).

**Bowen ratio from gradients.** With flux-gradient laws $H = -\rho c_p K_h\,\partial_z\bar{\theta}$ and $\lambda E = -\rho L_v K_w\,\partial_z\bar{q}$ for specific humidity $q$, equal diffusivities $K_h = K_w > 0$ and $\partial_z\bar{q} \ne 0$ give exactly

$$
B = \frac{c_p}{L_v}\,\frac{\partial_z\bar{\theta}}{\partial_z\bar{q}} .
$$

In the dilute approximation $q \approx \varepsilon e/p$ of the [humidity relations](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md), and if the pressure variation across the layer is negligible so that $\partial_z\bar{q} \approx (\varepsilon/p)\,\partial_z\bar{e}$, then for $\partial_z\bar{e} \ne 0$

$$
B \approx \gamma\,\frac{\partial_z\bar{\theta}}{\partial_z\bar{e}}, \qquad \gamma = \frac{c_p\,p}{\varepsilon L_v},
$$

and finite differences between two heights estimate $B \approx \gamma\,\Delta\theta/\Delta e$ when the gradients are adequately represented by them. This underlies the Bowen-ratio energy-balance method.

## Depends on

- [The evaporation rate converts back to the latent heat flux](../../../hydrology-and-surface-processes/part-01/latent-heat-flux-and-evaporation/evaporation-rate.md)
- [Saturation mixing ratio, specific humidity, and virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md)

## Proof depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md)

## Sources

- I. S. Bowen, The ratio of heat losses by conduction and by evaporation from any water surface, Phys. Rev. 27 (1926), 779–787, [DOI:10.1103/PhysRev.27.779](https://doi.org/10.1103/PhysRev.27.779)
- R. B. Stull, An Introduction to Boundary Layer Meteorology, Kluwer Academic Publishers (1988), Section 7.5.1, Eqs. (7.5.1a)–(7.5.1c), and Section 7.5.2, Eq. (7.5.2a), [DOI:10.1007/978-94-009-3027-8](https://doi.org/10.1007/978-94-009-3027-8)

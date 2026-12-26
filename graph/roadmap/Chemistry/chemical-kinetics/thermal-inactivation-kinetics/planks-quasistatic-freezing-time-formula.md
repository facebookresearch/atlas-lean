# Plank's quasistatic freezing-time formula for symmetric bodies

Plank's equation estimates the phase-change duration of a regular body by coupling convective heat removal at the surface with steady-state
conduction through the growing frozen shell while neglecting sensible heat in both phases.

**Theorem (Plank's quasistatic freezing-time formula).** Fix geometry dimension $d \in \{1, 2, 3\}$ and characteristic full size $a = 2 r_0 > 0$:

- $d = 1$: an infinite slab of full thickness $a = 2 r_0$ cooled symmetrically on both faces;
- $d = 2$: an infinite circular cylinder of diameter $a = 2 r_0$ cooled radially on its lateral boundary;
- $d = 3$: a sphere of diameter $a = 2 r_0$ cooled radially on its spherical surface.

Fix frozen-layer thermal conductivity $k_f > 0$, frozen mass density $\rho_f > 0$, latent heat of fusion per unit mass $\lambda > 0$, outer
convective heat transfer coefficient $h > 0$, freezing temperature $T_f$, and ambient cooling temperature $T_a < T_f$. Suppose the unfrozen core
radius or half-thickness $s : [0, t_f] \to [0, r_0]$ is continuous on $[0, t_f]$, differentiable on $(0, t_f)$ with $0 < s(t) < r_0$ there,
satisfies $s(0) = r_0$ and $s(t_f) = 0$, and evolves on $(0, t_f)$ under the quasistatic latent-heat balance equating latent heat release at
the moving front $s(t)$ to steady series conduction and outer convection across the frozen shell $[s(t), r_0]$:

$$
\begin{aligned}
d = 1: &\qquad -\rho_f \lambda \, s'(t) = \frac{T_f - T_a}{\frac{r_0 - s(t)}{k_f} + \frac{1}{h}}, \\
d = 2: &\qquad -\rho_f \lambda \, 2\pi s(t) \, s'(t) = \frac{T_f - T_a}{\frac{\ln(r_0/s(t))}{2\pi k_f} + \frac{1}{2\pi r_0 h}}, \\
d = 3: &\qquad -\rho_f \lambda \, 4\pi s(t)^2 \, s'(t) = \frac{T_f - T_a}{\frac{r_0 - s(t)}{4\pi k_f s(t) r_0} + \frac{1}{4\pi r_0^2 h}}.
\end{aligned}
$$

Then such a freezing trajectory $s$ and completion time $t_f > 0$ exist uniquely, and $t_f$ is given by Plank's formula

$$
t_f = \frac{\rho_f \lambda}{T_f - T_a}\left(P_d \frac{a}{h} + R_d \frac{a^2}{k_f}\right), \qquad P_d = \frac{1}{2d}, \quad R_d = \frac{1}{8d},
$$

so $(P_1, R_1) = (\tfrac{1}{2}, \tfrac{1}{8})$ for the slab, $(P_2, R_2) = (\tfrac{1}{4}, \tfrac{1}{16})$ for the infinite cylinder, and
$(P_3, R_3) = (\tfrac{1}{6}, \tfrac{1}{24})$ for the sphere.

## Depends on

- [Heat rate from a cylindrical sleeve to an ambient fluid](../../../Physics/thermodynamics-and-heat-transfer/cylindrical-insulation/sleeve-heat-rate.md)
- [Thermal resistance of layers and films in series](../../../Physics/thermodynamics-and-heat-transfer/thermal-resistance-of-layers-and-films-in-series/thermal-series-resistance.md)
- [Convective heat rate](../../../Physics/thermodynamics-and-heat-transfer/range-guarded-empirical-heat-transfer-correlatio/convective-heat-rate.md)

## Proof depends on

- [Heat rate from a cylindrical sleeve to an ambient fluid](../../../Physics/thermodynamics-and-heat-transfer/cylindrical-insulation/sleeve-heat-rate.md)
- [Thermal resistance of layers and films in series](../../../Physics/thermodynamics-and-heat-transfer/thermal-resistance-of-layers-and-films-in-series/thermal-series-resistance.md)
- [Convective heat rate](../../../Physics/thermodynamics-and-heat-transfer/range-guarded-empirical-heat-transfer-correlatio/convective-heat-rate.md)

## Sources

- M. E. Castell-Perez, "Freezing of Food", Chapter 6.1 in N. M. Holden, M. L. Wolfe, J. A. Ogejo and E. J. Cummins (eds.), [*Introduction to Biosystems Engineering*](https://doi.org/10.21061/IntroBiosystemsEngineering) (ASABE and Virginia Tech Publishing, 2020), pp. 11–13, Eq. (15) and Table 5, for Plank's freezing-time formula, the shape factors $P_d$ and $R_d$, and the quasistatic modeling assumptions.
- J. H. Lienhard IV and J. H. Lienhard V, [*A Heat Transfer Textbook*, sixth edition, version 6.00](https://ahtt.mit.edu/wp-content/uploads/2024/04/AHTTv600.pdf), §2.2, Example 2.2, pp. 61–62 (plane-wall conduction resistance), §2.3, Examples 2.4–2.5, pp. 66–69 (cylindrical shell conduction and outer convection resistances), and §5.7, Example 5.10, pp. 243–244 (spherical shell conduction resistance); the unified ODE derivation and endpoint regularity are derived here.

# Moist static energy conservation along hydrostatic adiabatic ascent

For an ideal-gas moist air parcel undergoing adiabatic ascent in hydrostatic pressure balance with constant specific heat $c_p$ and latent heat $L_v$ (neglecting buoyancy density differences), the moist static energy $h = c_p T + g z + L_v q$ is conserved along the parcel trajectory.

Let $c_p, g, L_v > 0$ be constant dry-air isobaric specific heat, gravitational acceleration, and latent heat of vaporization. For a parcel with temperature $T(z) > 0$, total pressure $p(z) > 0$, moist-air density $\rho(z) = p(z)/(R_d T_v(z)) > 0$ defined from [virtual temperature](saturation-mixing-ratio-and-specific-humidity.md) and the [ideal-gas density relation](../potential-temperature-and-poisson-s-relation/ideal-gas-density.md), and specific humidity $q(z) \in [0, 1]$ parameterized smoothly by altitude $z$ on an interval $I$, define its **moist static energy**

$$
h(z) = c_p T(z) + g z + L_v q(z).
$$

Suppose that on $I$ the pressure gradient satisfies $dp/dz = -\rho(z) g$ with $\rho$ the parcel density (buoyancy-density difference $\rho_e - \rho$ neglected), and the parcel obeys the first law of thermodynamics for adiabatic phase change (neglecting condensed-water heat capacity and the small difference between vapor and dry-air isobaric specific heats):

$$
c_p\,\frac{dT}{dz} - \frac{1}{\rho(z)}\frac{dp}{dz} + L_v\,\frac{dq}{dz} = 0.
$$

Then $dh/dz = 0$ identically on $I$, so $h(z_1) = h(z_2)$ for all $z_1, z_2 \in I$. In particular, for an unsaturated parcel ($dq/dz = 0$), the dry static energy $s_d = c_p T + g z$ is conserved, giving the dry adiabatic lapse rate $-dT/dz = \Gamma_d := g/c_p$.

## Depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](saturation-mixing-ratio-and-specific-humidity.md)
- [Density from the ideal-gas law](../potential-temperature-and-poisson-s-relation/ideal-gas-density.md)

## Proof depends on

- [Density from the ideal-gas law](../potential-temperature-and-poisson-s-relation/ideal-gas-density.md)

## Sources

- K. A. Emanuel, *Atmospheric Convection*, Oxford University Press (1994), Section 4.5, [OUP](https://global.oup.com/academic/product/atmospheric-convection-9780195066302).
- J. R. Holton and G. J. Hakim, *An Introduction to Dynamic Meteorology*, 5th ed., Academic Press (2013), Section 9.5, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8).
- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 2.6, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).

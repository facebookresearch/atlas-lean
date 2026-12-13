# Dry adiabatic lapse rate and conservation of dry static energy

**Theorem.** A dry ideal-gas parcel changing state reversibly and adiabatically while its pressure follows a hydrostatic environment of temperature $T_e$ cools at $dT/dz = -(g/c_p)(T/T_e)$; under neutral density matching $T = T_e$ this is the dry adiabatic lapse rate $\Gamma_d = g/c_p$ and dry static energy $c_p T + g z$ is conserved.

Let $g > 0$, $c_p > 0$ and $R_d \in (0, c_p)$ be constants, and set $\kappa = R_d/c_p$. Consider a parcel at height $z$ with temperature $T(z) > 0$ and pressure $p(z) > 0$, both differentiable in $z$. Assume:

- the parcel pressure equals the hydrostatic environmental pressure, $dp/dz = -g p/(R_d T_e)$, where $T_e(z) > 0$ is the environmental temperature and $p/(R_d T_e)$ the environmental [ideal-gas density](../../potential-temperature-and-poisson-s-relation/ideal-gas-density.md);
- the parcel changes state reversibly and adiabatically, so its [potential temperature](../../potential-temperature-and-poisson-s-relation/potential-temperature-const-of-poisson.md) $\theta = T (p_{\mathrm{ref}}/p)^{\kappa}$ is constant for a fixed $p_{\mathrm{ref}} > 0$.

Under these hypotheses

$$
\frac{dT}{dz} = -\frac{g}{c_p}\,\frac{T}{T_e}.
$$

Pressure balance alone does not force $T = T_e$; that is an additional hypothesis of neutral density matching. When it holds at every level, $dT/dz = -\Gamma_d$ with $\Gamma_d = g/c_p$, and $s_d = c_p T + g z$ satisfies $ds_d/dz = 0$. This corollary is the dry, vapor-free case of [moist static energy conservation](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md).

**Proof.** Logarithmic differentiation of $\theta = T (p_{\mathrm{ref}}/p)^{\kappa}$ gives $0 = T'/T - \kappa p'/p$, so $T' = \kappa T p'/p = -(R_d/c_p)\,T\,g/(R_d T_e)$. With $T = T_e$ this is $-g/c_p$, and then $s_d' = c_p T' + g = 0$.

For Earth's dry air, $g \approx 9.81\ \mathrm{m\,s^{-2}}$ and $c_p \approx 1004\ \mathrm{J\,kg^{-1}\,K^{-1}}$ give $\Gamma_d \approx 9.8\ \mathrm{K\,km^{-1}}$. A parcel warmer than its surroundings cools faster than $\Gamma_d$ by the factor $T/T_e$.

## Depends on

- [Potential temperature is conserved along a Poisson adiabat](../../potential-temperature-and-poisson-s-relation/potential-temperature-const-of-poisson.md)
- [Density from the ideal-gas law](../../potential-temperature-and-poisson-s-relation/ideal-gas-density.md)
- [Moist static energy conservation along hydrostatic adiabatic ascent](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md)

## Proof depends on

- [Potential temperature is conserved along a Poisson adiabat](../../potential-temperature-and-poisson-s-relation/potential-temperature-const-of-poisson.md)
- [Density from the ideal-gas law](../../potential-temperature-and-poisson-s-relation/ideal-gas-density.md)

## Sources

- J. M. Wallace and P. V. Hobbs, Atmospheric Science: An Introductory Survey, 2nd ed., Academic Press (2006), Section 3.4.2, [DOI:10.1016/C2009-0-00034-8](https://doi.org/10.1016/C2009-0-00034-8)
- R. T. Pierrehumbert, Principles of Planetary Climate, Cambridge University Press (2010), Section 2.4, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783)

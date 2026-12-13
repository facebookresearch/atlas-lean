# Conditional instability and potential convective instability criterion

**Theorem.** If $\varepsilon L_v > c_p T$ (so $\Gamma_m < \Gamma_d$), a lapse rate $\Gamma$ is absolutely stable below $\Gamma_m$, conditionally unstable between $\Gamma_m$ and $\Gamma_d$, and absolutely unstable above $\Gamma_d$; in the moist-static-energy model a layer lifted to saturation has $\Gamma > \Gamma_m^{h}$ exactly where $h$ fell with height.

Let $g, c_p, L_v > 0$, $\varepsilon = R_d/R_v \in (0, 1)$, $\Gamma_d = g/c_p$ ([dry adiabatic lapse rate](dry-adiabatic-lapse-rate-and-dry-static-energy.md)), and let $r_s(T, p) > 0$ be the saturation mixing ratio, differentiable with $\partial_T r_s > 0$.

**Parcel stability.** Let the environment have temperature $T_e$ with lapse rate $\Gamma = -dT_e/dz$ at $z_0$, and displace a parcel from $z_0$, where it has temperature $T_e(z_0)$, by $\delta z$ along a path with lapse rate $\Gamma_p$. Neglecting pressure perturbations, virtual-temperature corrections and mixing, the buoyancy acceleration is $g(T_p - T_e)/T_e = -N^2\delta z + o(\delta z)$ with

$$
N^2 = \frac{g}{T_e(z_0)}\,(\Gamma_p - \Gamma),
$$

the [oscillator equation](../../static-stability-of-a-dry-atmosphere/static-stability-oscillator.md) to first order: the displacement is stable when $\Gamma < \Gamma_p$, neutral when $\Gamma = \Gamma_p$, unstable when $\Gamma > \Gamma_p$. Take $\Gamma_p = \Gamma_d$ for an unsaturated parcel and $\Gamma_p = \Gamma_m$, the [saturated adiabatic lapse rate](../../moist-atmospheric-thermodynamics/moist-adiabatic-lapse-rate.md), for a saturated one.

**Three-way classification.** In the dilute model, with $x = L_v r_s/(R_d T) > 0$, $\Gamma_m = \Gamma_d (1 + x)/(1 + x\,\varepsilon L_v/(c_p T))$, so $\Gamma_m < \Gamma_d$ exactly when $\varepsilon L_v > c_p T$ (true in Earth's troposphere, where $c_p T < 3.1 \times 10^5$ and $\varepsilon L_v \approx 1.55 \times 10^6\ \mathrm{J\,kg^{-1}}$). Under that hypothesis: $\Gamma < \Gamma_m$ is stable for both parcels; $\Gamma_m < \Gamma < \Gamma_d$ is stable for unsaturated and unstable for saturated parcels; $\Gamma > \Gamma_d$ is unstable for both; $\Gamma = \Gamma_m$ or $\Gamma = \Gamma_d$ is neutral for the saturated or unsaturated parcel. If instead $c_p T > \varepsilon L_v$, then $\Gamma_m > \Gamma_d$ and the cases must be read off the sign of $N^2$ directly.

**Potential instability.** Work in the model in which every air sample conserves its [moist static energy](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md) $h = c_p T + g z + L_v r$ while lifted, where the mixing ratio $r$ is the dilute approximation to the linked page's specific humidity $q$, with $r$ fixed while unsaturated and $r = r_s$ once saturated, and where parcel and environment share a hydrostatic pressure profile $p(z)$ with derivative $p'$. In this model the local saturated lapse rate is

$$
\Gamma_m^{h} = \frac{g + L_v\,(\partial_p r_s)\,p'}{c_p + L_v\,\partial_T r_s},
$$

obtained from $dh/dz = 0$ along a saturated path; with $r_s = \varepsilon e_s/p$, the Clausius–Clapeyron slope and $p'/p = -g/(R_d T)$ it reduces to the dilute $\Gamma_m$ above. For saturated air let $h^{\ast}(z) = c_p T_e + g z + L_v r_s(T_e, p(z))$. Subtracting the derivative along the saturated path from the environmental derivative at the same $p'$ gives

$$
\frac{dh^{\ast}}{dz} = \bigl(c_p + L_v\,\partial_T r_s\bigr)\,(\Gamma_m^{h} - \Gamma),
$$

so in a saturated layer $dh^{\ast}/dz < 0$ exactly when $\Gamma > \Gamma_m^{h}$. Now lift a layer bodily by a map $z \mapsto Z(z)$ with $Z' > 0$ until it is saturated throughout. Each sample keeps its $h$, which then equals $h^{\ast}$ at its new level, and the increasing relabeling preserves the sign of the height derivative. Therefore the lifted layer has $\Gamma > \Gamma_m^{h}$, unstable to saturated displacements, exactly where $dh/dz < 0$ before lifting. The familiar criterion $d\theta_e/dz < 0$, with the pseudo-adiabatic [equivalent potential temperature](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md), is an approximate diagnostic of the same condition, since $\theta_e$ is not exactly invariant along this model's saturated path.

## Depends on

- [Saturated (moist) adiabatic lapse rate](../../moist-atmospheric-thermodynamics/moist-adiabatic-lapse-rate.md)
- [Equivalent potential temperature of moist air](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md)
- [Acceleration of a displaced parcel is minus N² times its displacement](../../static-stability-of-a-dry-atmosphere/static-stability-oscillator.md)
- [Dry adiabatic lapse rate and conservation of dry static energy](dry-adiabatic-lapse-rate-and-dry-static-energy.md)
- [Moist static energy conservation along hydrostatic adiabatic ascent](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md)

## Proof depends on

- [Saturated (moist) adiabatic lapse rate](../../moist-atmospheric-thermodynamics/moist-adiabatic-lapse-rate.md)
- [Equivalent potential temperature of moist air](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md)
- [Moist static energy conservation along hydrostatic adiabatic ascent](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md)

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 9.5, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
- J. M. Wallace and P. V. Hobbs, Atmospheric Science: An Introductory Survey, 2nd ed., Academic Press (2006), Section 3.6, [DOI:10.1016/C2009-0-00034-8](https://doi.org/10.1016/C2009-0-00034-8)

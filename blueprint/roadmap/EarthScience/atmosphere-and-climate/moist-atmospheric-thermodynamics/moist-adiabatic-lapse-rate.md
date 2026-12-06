# Saturated (moist) adiabatic lapse rate and comparison with the dry adiabat

A rising saturated air parcel cools at the saturated adiabatic lapse rate $\Gamma_m$, in which latent heat released by condensation offsets part of the expansional cooling.

Let $c_p, R_d, R_v, L_v, g > 0$ with $\varepsilon = R_d/R_v \in (0, 1)$, and set the dry adiabatic lapse rate $\Gamma_d = g/c_p > 0$. Consider a hydrostatic saturated air parcel ($T(z) > 0$, $p(z) > e_s(T(z))$) in the dilute-vapor limit ($r_s \approx \varepsilon e_s/p \ll 1$, $q_s \approx r_s$) obeying [moist static energy conservation](moist-static-energy-conservation.md) $c_p\,dT/dz + g + L_v\,dr_s/dz = 0$, the hydrostatic relation $dp/dz = -g p/(R_d T)$, and the [Clausius–Clapeyron equation](../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md) $de_s/dT = L_v e_s/(R_v T^2)$ (cf. [differential Clausius–Clapeyron](../../not-yet-classified/integrated-clausius-clapeyron/clausius-clapeyron-differential.md)).

**Vertical gradient of saturation mixing ratio.** Differentiating $r_s = \varepsilon e_s(T)/p$ along the parcel path gives

$$
\frac{dr_s}{dz} = r_s\left(\frac{L_v}{R_v T^2}\frac{dT}{dz} - \frac{1}{p}\frac{dp}{dz}\right) = r_s\left(\frac{\varepsilon L_v}{R_d T^2}\frac{dT}{dz} + \frac{g}{R_d T}\right).
$$

**Saturated (moist) adiabatic lapse rate.** Substituting into $c_p\,dT/dz + g + L_v\,dr_s/dz = 0$ uniquely determines $\Gamma_m = -(dT/dz)_{\mathrm{sat}}$:

$$
\Gamma_m = \Gamma_d\,\frac{1 + \dfrac{L_v r_s}{R_d T}}{1 + \dfrac{\varepsilon L_v^2 r_s}{c_p R_d T^2}} > 0.
$$

## Depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](saturation-mixing-ratio-and-specific-humidity.md)
- [Moist static energy conservation along hydrostatic adiabatic ascent](moist-static-energy-conservation.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Clausius-Clapeyron equation, differential form](../../not-yet-classified/integrated-clausius-clapeyron/clausius-clapeyron-differential.md)

## Proof depends on

- [Moist static energy conservation along hydrostatic adiabatic ascent](moist-static-energy-conservation.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Density from the ideal-gas law](../potential-temperature-and-poisson-s-relation/ideal-gas-density.md)

## Expansion

Derived here, not stated in the cited sources:

**Comparison with the dry adiabat.** For $r_s > 0$, the strict inequality $\Gamma_m < \Gamma_d$ holds if and only if $c_p T < \varepsilon L_v$ (equivalently $T < R_d L_v / (R_v c_p)$, approximately $1548\,\mathrm{K}$ for water vapor in dry air, satisfied throughout Earth's atmosphere). As $r_s \to 0^+$ (cold upper troposphere), $\Gamma_m \to \Gamma_d$.

## Sources

- J. R. Holton and G. J. Hakim, *An Introduction to Dynamic Meteorology*, 5th ed., Academic Press (2013), Section 9.5, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8).
- C. F. Bohren and B. A. Albrecht, *Atmospheric Thermodynamics*, Oxford University Press (1998), Section 6.5, [OUP](https://global.oup.com/academic/product/atmospheric-thermodynamics-9780195099041).
- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press (2010), Section 2.6, [DOI:10.1017/CBO9780511780783](https://doi.org/10.1017/CBO9780511780783).

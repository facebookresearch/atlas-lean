# Espy lifting condensation level height formula

**Theorem.** If the parcel temperature falls at the constant dry rate and its dew point at a constant dew-point lapse rate, the two lines meet at the single height $z_{\mathrm{LCL}} = (T_0 - T_{d0})/(\Gamma_d - \Gamma_{\mathrm{dew}})$; this is the lifting condensation level when $\Gamma_d T_{d0} > \Gamma_{\mathrm{dew}} T_0$ and the height lies in the model's valid layer.

Let a parcel start at $z = 0$ with temperature $T_0 > 0$ and dew point $T_{d0} \in (0, T_0]$ ([dew point](dew-point-and-frost-point-temperature.md)). Lifted without condensation it follows the [dry adiabat](dry-adiabatic-lapse-rate-and-dry-static-energy.md) $T(z) = T_0 - \Gamma_d z$. In the linearized model its dew point falls at a constant rate, $T_d(z) = T_{d0} - \Gamma_{\mathrm{dew}} z$, with constants $\Gamma_d > \Gamma_{\mathrm{dew}} > 0$; let both formulas be valid on a layer $[0, z_{\mathrm{top}}]$.

**Intersection.** $T(z) - T_d(z) = (T_0 - T_{d0}) - (\Gamma_d - \Gamma_{\mathrm{dew}})\,z$ is strictly decreasing, so the two affine functions meet at exactly one height

$$
z_{\mathrm{LCL}} = \frac{T_0 - T_{d0}}{\Gamma_d - \Gamma_{\mathrm{dew}}} \ge 0, \qquad T(z_{\mathrm{LCL}}) = T_d(z_{\mathrm{LCL}}) = \frac{\Gamma_d T_{d0} - \Gamma_{\mathrm{dew}} T_0}{\Gamma_d - \Gamma_{\mathrm{dew}}} .
$$

**Physical LCL.** The common temperature is positive exactly when $\Gamma_d T_{d0} > \Gamma_{\mathrm{dew}} T_0$. Under that condition and $z_{\mathrm{LCL}} \le z_{\mathrm{top}}$, $T > T_d$ (unsaturated) on $[0, z_{\mathrm{LCL}})$ and $T = T_d > 0$ (saturated) at $z_{\mathrm{LCL}}$, so this height is the [lifting condensation level](../../moist-atmospheric-thermodynamics/lcl-lfc-and-equilibrium-level.md) of the linearized model; it is zero exactly when the parcel starts saturated. Without these conditions the formula gives only the intersection of two affine functions: for example $T_0 = 300\ \mathrm{K}$, $T_{d0} = 30\ \mathrm{K}$, $\Gamma_d = 10$ and $\Gamma_{\mathrm{dew}} = 2\ \mathrm{K\,km^{-1}}$ give $z = 33.75\ \mathrm{km}$ at a negative temperature.

With $\Gamma_d \approx 9.8\ \mathrm{K\,km^{-1}}$ and $\Gamma_{\mathrm{dew}} \approx 1.8\ \mathrm{K\,km^{-1}}$ for ordinary near-surface conditions, the denominator is about $8\ \mathrm{K\,km^{-1}}$, giving Espy's estimate $z_{\mathrm{LCL}} \approx 125\ \mathrm{m\,K^{-1}} \times (T_0 - T_{d0})$. The formula is exact for constant lapse rates; in the exact model $\Gamma_{\mathrm{dew}}$ varies through both $T_d^2$ and $1/T_{v,e}$, and the estimate is an approximation.

## Depends on

- [Lifting condensation level, level of free convection, and equilibrium level](../../moist-atmospheric-thermodynamics/lcl-lfc-and-equilibrium-level.md)
- [Dry adiabatic lapse rate and conservation of dry static energy](dry-adiabatic-lapse-rate-and-dry-static-energy.md)
- [Dew-point temperature and constant-mixing-ratio dew-point lapse rate](dew-point-and-frost-point-temperature.md)

## Proof depends on

- [Dry adiabatic lapse rate and conservation of dry static energy](dry-adiabatic-lapse-rate-and-dry-static-energy.md)
- [Dew-point temperature and constant-mixing-ratio dew-point lapse rate](dew-point-and-frost-point-temperature.md)

## Sources

- C. F. Bohren and B. A. Albrecht, Atmospheric Thermodynamics, Oxford University Press (1998), Section 6.4
- M. G. Lawrence, The Relationship between Relative Humidity and the Dewpoint Temperature in Moist Air, Bull. Amer. Meteor. Soc. 86 (2005), 225–233, [DOI:10.1175/BAMS-86-2-225](https://doi.org/10.1175/BAMS-86-2-225)

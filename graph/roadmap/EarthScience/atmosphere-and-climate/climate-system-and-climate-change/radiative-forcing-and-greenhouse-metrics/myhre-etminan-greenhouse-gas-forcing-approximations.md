# Myhre–Etminan radiative forcing formulas for CO2, CH4, and N2O

The simplified forcing expressions for well-mixed greenhouse gases are defined as fits to line-by-line radiative transfer: logarithmic in carbon dioxide concentration and proportional to differences of square roots for methane and nitrous oxide, with a correction for overlap of their absorption bands.

Let $C, C_0 > 0$ denote carbon dioxide mole fractions in ppm, and $M, M_0 > 0$ and $N, N_0 > 0$ methane and nitrous oxide mole fractions in ppb, with subscript $0$ marking the reference (for example pre-industrial) state. Forcings are stratospheric-adjusted [radiative forcings](radiative-forcing-instantaneous-adjusted-and-effective.md) in $\mathrm{W\,m^{-2}}$, global and annual means.

**Myhre et al. (1998).** With the overlap function

$$
f(M, N) = 0.47\,\ln\!\left[1 + 2.01\times 10^{-5}\,(MN)^{0.75} + 5.31\times 10^{-15}\,M\,(MN)^{1.52}\right],
$$

the forcings are defined by

$$
\Delta F_{\mathrm{CO_2}} = 5.35\,\ln\frac{C}{C_0}, \qquad \Delta F_{\mathrm{CH_4}} = 0.036\bigl(\sqrt{M} - \sqrt{M_0}\bigr) - \bigl[f(M, N_0) - f(M_0, N_0)\bigr],
$$

$$
\Delta F_{\mathrm{N_2O}} = 0.12\bigl(\sqrt{N} - \sqrt{N_0}\bigr) - \bigl[f(M_0, N) - f(M_0, N_0)\bigr].
$$

The carbon dioxide formula gives $5.35\ln 2 \approx 3.7\,\mathrm{W\,m^{-2}}$ for doubling; its logarithmic form is the band-wing mechanism of [logarithmic CO2 forcing](../../radiative-convective-equilibrium/exponential-band-wing-logarithmic-co2-forcing.md).

**Etminan et al. (2016).** With the means $\bar{C} = (C + C_0)/2$, $\bar{M} = (M + M_0)/2$, $\bar{N} = (N + N_0)/2$, the revised forcings are

$$
\Delta F_{\mathrm{CO_2}} = \bigl[a_1(C - C_0)^2 + b_1\lvert C - C_0\rvert + c_1\bar{N} + 5.36\bigr]\ln\frac{C}{C_0},
$$

$$
\Delta F_{\mathrm{N_2O}} = \bigl[a_2\bar{C} + b_2\bar{N} + c_2\bar{M} + 0.117\bigr]\bigl(\sqrt{N} - \sqrt{N_0}\bigr), \qquad \Delta F_{\mathrm{CH_4}} = \bigl[a_3\bar{M} + b_3\bar{N} + 0.043\bigr]\bigl(\sqrt{M} - \sqrt{M_0}\bigr),
$$

with $a_1 = -2.4\times 10^{-7}$, $b_1 = 7.2\times 10^{-4}$, $c_1 = -2.1\times 10^{-4}$, $a_2 = -8.0\times 10^{-6}$, $b_2 = 4.2\times 10^{-6}$, $c_2 = -4.9\times 10^{-6}$, $a_3 = -1.3\times 10^{-6}$, $b_3 = -8.2\times 10^{-6}$, in units making each bracket $\mathrm{W\,m^{-2}}$ (per unit $\ln$ for carbon dioxide, per $\sqrt{\mathrm{ppb}}$ for the others). Every bracket is symmetric in the two endpoints, so each formula is antisymmetric under reversal: the forcing from $C$ back to $C_0$ is exactly minus the forcing from $C_0$ to $C$, and likewise for methane and nitrous oxide; the absolute value $\lvert C - C_0\rvert$ is what makes this hold for carbon dioxide. The bracket coefficients replace the single overlap function by concentration-dependent band overlaps, and the methane expression includes its shortwave (near-infrared) absorption, which raises methane forcing relative to the 1998 formula by an amount that depends on the endpoints (roughly 17 to 27 percent in the cases Etminan and co-authors report).

Validity: the Etminan fits are stated for $180 \le C \le 2000$ ppm, $340 \le M \le 3500$ ppb and $200 \le N \le 525$ ppb, and both the reference and the perturbed concentrations must lie in these ranges; outside these ranges, or for effective rather than adjusted forcing, they should not be applied without the corrections of later assessments. Being fits, they carry the uncertainty of the underlying line-by-line calculations and of the assumed atmospheric profiles, and the square-root laws reflect band centres that are moderately thick, not optically thin.

## Depends on

- [Logarithmic CO2 radiative forcing from exponential absorption band wings](../../radiative-convective-equilibrium/exponential-band-wing-logarithmic-co2-forcing.md)
- [Instantaneous, stratospheric-adjusted, and effective radiative forcing](radiative-forcing-instantaneous-adjusted-and-effective.md)

## Proof depends on

None.

## Sources

- G. Myhre, E. J. Highwood, K. P. Shine, and F. Stordal, New estimates of radiative forcing due to well mixed greenhouse gases, Geophys. Res. Lett. 25 (1998), 2715–2718, [DOI:10.1029/98GL01908](https://doi.org/10.1029/98GL01908)
- M. Etminan, G. Myhre, E. J. Highwood, and K. P. Shine, Radiative forcing of carbon dioxide, methane, and nitrous oxide: A significant revision of the methane radiative forcing, Geophys. Res. Lett. 43 (2016), 12614–12623, [DOI:10.1002/2016GL071930](https://doi.org/10.1002/2016GL071930)

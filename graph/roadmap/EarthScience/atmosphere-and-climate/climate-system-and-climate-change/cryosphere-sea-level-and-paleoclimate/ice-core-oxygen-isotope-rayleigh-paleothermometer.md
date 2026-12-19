# Dansgaard ice-core oxygen-isotope Rayleigh paleothermometer

Combining Rayleigh distillation of heavy isotopes with Clausius–Clapeyron depletion of moisture in an air mass cooling at constant pressure gives a strictly positive isotope–temperature sensitivity when the condensate preferentially takes up the heavy isotope ($\alpha > 1$), the basis for reading past temperature from the oxygen-isotope ratio of polar ice.

Let an air mass at fixed total pressure cool from an initial temperature $T_0 > 0$ to $T \in (0, T_0]$ while staying saturated, with all condensate removed immediately (an open Rayleigh system with no re-evaporation). Let $f \in (0, 1]$ be the fraction of the initial light-isotopologue vapour remaining (for a trace heavy isotope, equal to the fraction of total vapour remaining to excellent approximation), $R$ the heavy-isotope ratio (for example $^{18}\mathrm{O}/^{16}\mathrm{O}$) of the remaining vapour with initial value $R_0 > 0$, and $\alpha > 0$ the equilibrium condensate–vapour fractionation factor, assumed constant. The [Rayleigh fractionation law](../../../geochemistry-and-biogeochemical-cycles/rayleigh-fractionation/rayleigh-has-deriv-at.md) gives $R(f) = R_0 f^{\alpha - 1}$, exact for this definition of $f$ (with $f$ taken as the total-vapour fraction, mass conservation gives instead $d\ln R/d\ln f = (\alpha - 1)(1 + R)/(1 + \alpha R)$, which reduces to $\alpha - 1$ in the trace limit $R \ll 1$), and condensate formed at that moment has ratio $R_p = \alpha R$. In the dilute limit at fixed pressure, the specific humidity is proportional to the saturation vapour pressure, so, in the trace limit, $f = e_s(T)/e_s(T_0)$ with $e_s$ obeying the [Clausius–Clapeyron law](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md) with constant latent heat $L_v > 0$ and vapour gas constant $R_v > 0$.

**Theorem.** Then, in this trace-isotope, dilute-vapour model (where the equalities below are exact), for every $T \in (0, T_0]$,

$$
\ln\frac{R(T)}{R_0} = -(\alpha - 1)\,\frac{L_v}{R_v}\left(\frac{1}{T} - \frac{1}{T_0}\right), \qquad \frac{d\ln R}{dT} = \frac{d\ln R_p}{dT} = (\alpha - 1)\,\frac{L_v}{R_v T^2} .
$$

Hence, if $\alpha > 1$ (the heavy isotope is preferentially condensed, as for $^{18}\mathrm{O}$ in liquid or ice relative to vapour), the isotope ratio of both the vapour and the precipitation is strictly increasing in $T$: colder condensation sites receive isotopically lighter precipitation. In delta notation $\delta_p = R_p/R_{\mathrm{std}} - 1$ relative to a standard ratio $R_{\mathrm{std}} > 0$ (dimensionless; values in per mil are $1000\,\delta_p$), the sensitivity is $d\delta_p/dT = (1 + \delta_p)(\alpha - 1)L_v/(R_v T^2) > 0$.

Proof sketch: by the chain rule, $dR/dT = (dR/df)(df/dT)$ with $dR/df = (\alpha - 1)R/f$ from the Rayleigh derivative and $df/dT = f\,L_v/(R_v T^2)$ from the Clausius–Clapeyron derivative, so $d\ln R/dT = (\alpha - 1)L_v/(R_v T^2)$; integrating from $T_0$ gives the closed form, and $R_p = \alpha R$ with constant $\alpha$ has the same logarithmic derivative.

Assumptions and validity: constant $\alpha$ (in reality $\alpha - 1$ for $^{18}\mathrm{O}$ is of order $10^{-2}$ near $0\,^\circ\mathrm{C}$ and grows as temperature falls), isobaric cooling (real air masses also ascend), equilibrium fractionation (kinetic effects in snow formation are neglected) and an unchanged moisture source. Dansgaard's spatial isotope–temperature slope need not equal the temporal slope at one ice-core site; Jouzel and co-authors discuss when it does, for example under changes in source conditions or precipitation seasonality.

## Depends on

- [Derivative of the Rayleigh fractionation law](../../../geochemistry-and-biogeochemical-cycles/rayleigh-fractionation/rayleigh-has-deriv-at.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Proof depends on

- [Derivative of the Rayleigh fractionation law](../../../geochemistry-and-biogeochemical-cycles/rayleigh-fractionation/rayleigh-has-deriv-at.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Sources

- W. Dansgaard, Stable isotopes in precipitation, Tellus 16 (1964), 436–468, [DOI:10.3402/tellusa.v16i4.8993](https://doi.org/10.3402/tellusa.v16i4.8993)
- J. Jouzel, R. B. Alley, K. M. Cuffey, et al., Validity of the temperature reconstruction from water isotopes in ice cores, J. Geophys. Res. 102 (1997), 26471–26487, [DOI:10.1029/97JC01283](https://doi.org/10.1029/97JC01283)

# Wet-bulb potential temperature from the saturated pseudoadiabat

The diagram wet-bulb potential temperature $\theta_w$ of a parcel is defined as the temperature at the reference pressure $p_0$ on the saturated pseudoadiabat through the parcel's lifting condensation level, where pseudoadiabats are defined as the level sets of the saturated equivalent potential temperature.

**Pseudoadiabats.** Let $c_p > R_d > 0$, $L_v > 0$ (constant), $R_v > 0$, $\kappa = R_d/c_p$ and $p_0 > 0$. For saturated air at $(T, p)$ with $T > 0$ and $e_s(T) < p$, let $\theta_e^{\ast}(T, p) = T(p_0/p)^{\kappa}\exp(L_v r_s(T, p)/(c_p T))$ be the pseudo-adiabatic [equivalent potential temperature](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md) evaluated at saturation, with $r_s = \varepsilon e_s/(p - e_s)$. The saturated pseudoadiabat through a point $(p_1, T_1)$ is defined as the level set $\{\theta_e^{\ast} = \theta_e^{\ast}(T_1, p_1)\}$; this is the diagram convention, and its curves need not coincide with moist-static-energy adiabats.

**Admissible interval.** At $p = p_0$ the potential temperature equals $T'$, so $\Theta(T') = \theta_e^{\ast}(T', p_0) = T'\exp(L_v r_s(T', p_0)/(c_p T'))$. On the single interval

$$
I = \{T' > 0 : e_s(T') < p_0,\ L_v > R_v T'\},
$$

$\Theta$ is continuous and strictly increasing: by the [Clausius–Clapeyron derivative](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md) $de_s/dT = L_v e_s/(R_v T^2)$, $d\ln r_s/dT' = (L_v/(R_v T'^2))\,p_0/(p_0 - e_s) \ge L_v/(R_v T'^2) > 1/T'$, so $r_s/T'$ increases with $T'$.

**Definition.** Let the parcel's [lifting condensation level](normands-rule-for-thermodynamic-diagrams.md) be $(p_L, T_L)$, the pressure-coordinate diagram LCL where the dry Poisson adiabat $T_0(p/p_s)^{\kappa}$ through the parcel's state $(p_s, T_0)$ meets its saturation mixing-ratio line, and let $\theta_e^{\ast}(T_L, p_L)$ lie in $\Theta(I)$. The diagram wet-bulb potential temperature is defined as the unique $\theta_w \in I$ with

$$
\Theta(\theta_w) = \theta_e^{\ast}(T_L, p_L).
$$

Graphically, $\theta_w$ is read by following the saturated pseudoadiabat from the LCL to $p_0$; the same level set passes through the parcel's pseudoadiabatic diagram wet-bulb point $(p, T_w^{\mathrm{pa}})$ defined on the Normand page, whenever that point exists, and not in general through the moist-static-energy or isobaric wet-bulb point. The label is unchanged by dry adiabatic ascent below the LCL, which conserves potential temperature and mixing ratio and so leaves $(p_L, T_L)$ fixed, and by saturated pseudo-adiabatic ascent along the level set above it. The customary reference is $p_0 = 1000\ \mathrm{hPa}$. Entropy-based reversible labels are treated on the linked equivalent-potential-temperature page.

## Depends on

- [Equivalent potential temperature of moist air](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md)
- [Normand's rule for thermodynamic diagrams](normands-rule-for-thermodynamic-diagrams.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Proof depends on

- [Equivalent potential temperature of moist air](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Sources

- J. M. Wallace and P. V. Hobbs, Atmospheric Science: An Introductory Survey, 2nd ed., Academic Press (2006), Sections 3.5.5–3.5.6, [DOI:10.1016/C2009-0-00034-8](https://doi.org/10.1016/C2009-0-00034-8)
- K. A. Emanuel, Atmospheric Convection, Oxford University Press (1994), Section 4.5, [OUP](https://global.oup.com/academic/product/atmospheric-convection-9780195066302)

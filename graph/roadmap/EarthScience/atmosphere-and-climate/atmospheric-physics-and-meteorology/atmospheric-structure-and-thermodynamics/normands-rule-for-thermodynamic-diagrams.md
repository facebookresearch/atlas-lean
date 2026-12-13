# Normand's rule for thermodynamic diagrams

**Theorem.** On a thermodynamic diagram the dry Poisson adiabat through a parcel's state and the saturation mixing-ratio line through its dew point meet at one point, the LCL; if the LCL's pseudo-adiabatic label lies in the stated monotone image, the pseudoadiabat through the LCL meets the starting isobar at a unique diagram wet-bulb temperature $T_w^{\mathrm{pa}}$.

**Diagram setting.** Let $c_p > R_d > 0$, $\kappa = R_d/c_p$, $\varepsilon = R_d/R_v \in (0, 1)$, constant $L_v > 0$, and let $e_s(T) = e_{s0}\exp((L_v/R_v)(1/T_* - 1/T))$ be the Clausius–Clapeyron saturation vapor pressure for constants $e_{s0}, T_* > 0$, with saturation mixing ratio $r_s(T, p) = \varepsilon e_s(T)/(p - e_s(T))$ where $e_s(T) < p$. A parcel at pressure $p_s > 0$ has temperature $T_0 > 0$ with $e_s(T_0) < p_s$ and mixing ratio $r_0 \in (0, r_s(T_0, p_s))$, with [dew point](dew-point-and-frost-point-temperature.md) $T_{d0}$ given by $r_s(T_{d0}, p_s) = r_0$. Assume $\varepsilon L_v > c_p T_0$. In pressure coordinates define, for $0 < p \le p_s$, the dry Poisson adiabat $T_\theta(p) = T_0 (p/p_s)^{\kappa}$, the line of constant [potential temperature](dry-adiabatic-lapse-rate-and-dry-static-energy.md), and the mixing-ratio isopleth $T_r(p)$ by $r_s(T_r(p), p) = r_0$.

**LCL.** Under these hypotheses there is exactly one $p_L \in (0, p_s)$ with $T_\theta(p_L) = T_r(p_L) =: T_L$, the [lifting condensation level](../../moist-atmospheric-thermodynamics/lcl-lfc-and-equilibrium-level.md) of the diagram.

**Pseudoadiabatic diagram wet-bulb temperature.** Let $\theta_e^{\ast}(T, p) = T(p_{\mathrm{ref}}/p)^{\kappa}\exp(L_v r_s(T, p)/(c_p T))$ be the saturated pseudo-adiabatic [equivalent potential temperature](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md) for a fixed $p_{\mathrm{ref}} > 0$. On $I_s = \{T' > 0 : e_s(T') < p_s,\ L_v > R_v T'\}$ the map $T' \mapsto \theta_e^{\ast}(T', p_s)$ is strictly increasing. If $\theta_e^{\ast}(T_L, p_L)$ lies in its image $\theta_e^{\ast}(I_s, p_s)$, define $T_w^{\mathrm{pa}}$ as the unique $T' \in I_s$ with $\theta_e^{\ast}(T', p_s) = \theta_e^{\ast}(T_L, p_L)$. The pseudoadiabat through $(p_s, T_w^{\mathrm{pa}})$ then passes through the LCL, so the three diagram curves are concurrent.

**Proof.** By the [Clausius–Clapeyron derivative](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md), along the dry adiabat $d\ln e_s/d\ln p = \kappa L_v/(R_v T_\theta) = \varepsilon L_v/(c_p T_\theta) > 1$, because $T_\theta \le T_0$. Hence $e_s(T_\theta(p))/p$ increases with $p$ and stays below $1$ on $(0, p_s]$, and

$$
\frac{d\ln r_s(T_\theta(p), p)}{d\ln p} = \frac{p}{p - e_s}\left(\frac{\varepsilon L_v}{c_p T_\theta} - 1\right) > 0 .
$$

So $p \mapsto r_s(T_\theta(p), p)$ is continuous and strictly increasing, exceeds $r_0$ at $p_s$, and tends to $0$ as $p \to 0^{+}$ because $e_s(T_\theta(p))$ decays like $\exp(-c\,p^{-\kappa})$ with $c > 0$; it equals $r_0$ at exactly one $p_L$. For the inverse, $\partial_{T'}\ln r_s = (L_v/(R_v T'^2))\,p_s/(p_s - e_s) > 1/T'$ on $I_s$, so $\ln\theta_e^{\ast}(T', p_s) = \ln T' + \kappa\ln(p_{\mathrm{ref}}/p_s) + L_v r_s/(c_p T')$ is strictly increasing.

**Example.** With $L_v = 2.5 \times 10^6\ \mathrm{J\,kg^{-1}}$, $R_v = 461.5$, $R_d = 287$, $c_p = 1004\ \mathrm{J\,kg^{-1}\,K^{-1}}$, $e_s(273.15\ \mathrm{K}) = 611.2\ \mathrm{Pa}$, $p_s = p_{\mathrm{ref}} = 100\ \mathrm{kPa}$, $T_0 = 300\ \mathrm{K}$ and $r_0 = r_s(290\ \mathrm{K}, p_s) - c_p(10\ \mathrm{K})/L_v \approx 0.0082533$, the LCL is $p_L \approx 79.178\ \mathrm{kPa}$, $T_L \approx 280.631\ \mathrm{K}$, and $T_w^{\mathrm{pa}} \approx 290.178\ \mathrm{K}$, while the [isobaric wet-bulb temperature](isobaric-wet-bulb-temperature-and-psychrometric-equation.md) is $T_w = 290\ \mathrm{K}$.

**Separate moist-static-energy model.** In a different model, heights $z \in [z_0, z_{\mathrm{top}}]$ carry a shared decreasing hydrostatic profile $p(z)$ with $p(z_0) = p_s$, and samples conserve [moist static energy](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md) $h = c_p T + g z + L_v r$, so dry ascent follows the affine line $T_0 - (g/c_p)(z - z_0)$. If that line meets the isopleth $r_s(T, p(z)) = r_0$ at a unique height $z_L^{h}$ with temperature $T_L^{h}$, define $T_w^{\mathrm{MSE}}$ by $c_p T_w^{\mathrm{MSE}} + g z_0 + L_v r_s(T_w^{\mathrm{MSE}}, p_s) = c_p T_L^{h} + g z_L^{h} + L_v r_0$. Since the affine line conserves $c_p T + g z$, the right side equals $g z_0 + c_p T_0 + L_v r_0$, so $T_w^{\mathrm{MSE}} = T_w$ by strict monotonicity of $T \mapsto c_p T + L_v r_s(T, p_s)$ and the isobaric wet-bulb theorem. This model's LCL coincides with the diagram LCL when $p(z) = p_s[(T_0 - g(z - z_0)/c_p)/T_0]^{c_p/R_d}$ on the layer, so that the two dry curves agree; in general they differ, and the equality $T_w^{\mathrm{MSE}} = T_w$ belongs to this model only.

## Depends on

- [Lifting condensation level, level of free convection, and equilibrium level](../../moist-atmospheric-thermodynamics/lcl-lfc-and-equilibrium-level.md)
- [Saturated (moist) adiabatic lapse rate](../../moist-atmospheric-thermodynamics/moist-adiabatic-lapse-rate.md)
- [Dew-point temperature and constant-mixing-ratio dew-point lapse rate](dew-point-and-frost-point-temperature.md)
- [Isobaric wet-bulb temperature and psychrometric equation](isobaric-wet-bulb-temperature-and-psychrometric-equation.md)
- [Moist static energy conservation along hydrostatic adiabatic ascent](../../moist-atmospheric-thermodynamics/moist-static-energy-conservation.md)
- [Equivalent potential temperature of moist air](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Proof depends on

- [Saturated (moist) adiabatic lapse rate](../../moist-atmospheric-thermodynamics/moist-adiabatic-lapse-rate.md)
- [Isobaric wet-bulb temperature and psychrometric equation](isobaric-wet-bulb-temperature-and-psychrometric-equation.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Equivalent potential temperature of moist air](../../moist-atmospheric-thermodynamics/equivalent-potential-temperature.md)

## Sources

- J. M. Wallace and P. V. Hobbs, Atmospheric Science: An Introductory Survey, 2nd ed., Academic Press (2006), Sections 3.5.5–3.5.6, [DOI:10.1016/C2009-0-00034-8](https://doi.org/10.1016/C2009-0-00034-8)
- C. F. Bohren and B. A. Albrecht, Atmospheric Thermodynamics, Oxford University Press (1998), Section 6.6

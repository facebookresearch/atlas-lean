# O'Gorman–Schneider Clausius–Clapeyron scaling of extreme precipitation

Writing extreme precipitation as the vertical integral of upward velocity times the rate at which saturation specific humidity falls along a moist adiabat shows that, at unchanged extreme vertical velocity and pressure limits, its fractional change is a positively weighted average of the local fractional changes of that condensation rate.

Let an extreme precipitation event have a saturated column between fixed pressures $p_t$ and $p_s$ with $0 < p_t < p_s$, gravity $g > 0$, pressure velocity $\omega_e(p) \le 0$ (upward motion) and temperature following a [moist adiabat](../../moist-atmospheric-thermodynamics/moist-adiabatic-lapse-rate.md) of saturation equivalent potential temperature $\theta_e^{\ast}$. Write $\gamma(p) = (\partial q_s/\partial p)\big|_{\theta_e^{\ast}} \ge 0$ for the derivative of saturation specific humidity along that moist adiabat ($q_s$ decreases upward). Assume $\omega_e$ and $\gamma$ are measurable with $0 < \int_{p_t}^{p_s}\bigl(-\omega_e\gamma\bigr)\,dp < \infty$, and that all condensate formed in saturated ascent precipitates immediately (precipitation efficiency one), with condensation by other processes negligible, so that

$$
P_e = -\frac{1}{g}\int_{p_t}^{p_s}\omega_e(p)\,\gamma(p)\,dp > 0 .
$$

**Theorem.** Suppose the climate warms with $\omega_e$, $p_t$ and $p_s$ unchanged, and $\gamma$ changes to $\gamma + \Delta\gamma$ with $\Delta\gamma(p) = \varepsilon(p)\,\gamma(p)$ for a bounded measurable multiplier $\varepsilon$. On $\{\gamma > 0\}$, $\varepsilon = \Delta\gamma/\gamma$ is the fractional change of the along-adiabat derivative (not $\Delta q_s/q_s$); on $\{\gamma = 0\}$ the hypothesis requires $\Delta\gamma = 0$, and $\varepsilon$ may be chosen arbitrarily there. Then

$$
\frac{\Delta P_e}{P_e} = \int_{p_t}^{p_s} w(p)\,\varepsilon(p)\,dp, \qquad w(p) = \frac{-\omega_e(p)\,\gamma(p)}{\int_{p_t}^{p_s}\bigl(-\omega_e\,\gamma\bigr)\,dp'} \ge 0, \qquad \int_{p_t}^{p_s} w\,dp = 1,
$$

so $\Delta P_e/P_e$ lies between the essential infimum and supremum of $\varepsilon$ on the set where $w > 0$; in particular, if $\varepsilon$ is constant, $\Delta P_e/P_e = \varepsilon$.

Proof sketch: $P_e$ is positive and finite by the integrability assumption. With $\omega_e$ and both pressure limits fixed, $\Delta P_e = -g^{-1}\int_{p_t}^{p_s}\omega_e\,\varepsilon\,\gamma\,dp$, and dividing by $P_e$ gives the weighted mean. Layers with $\gamma = 0$ carry zero weight, so the arbitrary choice of $\varepsilon$ there does not matter. If the pressure limits moved, or if warming created condensation ($\Delta\gamma > 0$) in layers where $\gamma = 0$, those contributions would have to be added separately to $\Delta P_e$.

Interpretation: $\varepsilon(p)$ is the change in the condensation rate per unit pressure along the warmer moist adiabat. It is related to, but not equal to, the local Clausius–Clapeyron rate $L_v\Delta T/(R_vT^2)$ of $q_s$ at fixed pressure, because the moist adiabat itself changes with warming; O'Gorman and Schneider find in simulations that precipitation extremes follow this condensation-rate scaling, weighted toward the levels of strongest upward mass flux, rather than the surface humidity. Unlike global-mean precipitation, which is limited by the [energetic constraint](../climate-sensitivity-feedbacks-and-energy-balance/hydrological-sensitivity-clausius-clapeyron-vs-energetic-constraint.md), this scaling contains no energy-budget term. Changes in $\omega_e$ (dynamical contributions) and in precipitation efficiency add to the thermodynamic term and are outside the theorem.

## Depends on

- [Saturated (moist) adiabatic lapse rate](../../moist-atmospheric-thermodynamics/moist-adiabatic-lapse-rate.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Energetic constraint on global-mean hydrological sensitivity and convective slowdown](../climate-sensitivity-feedbacks-and-energy-balance/hydrological-sensitivity-clausius-clapeyron-vs-energetic-constraint.md)

## Proof depends on

None.

## Sources

- P. A. O'Gorman and T. Schneider, The physical basis for increases in precipitation extremes in simulations of 21st-century climate change, Proc. Natl. Acad. Sci. USA 106 (2009), 14773–14777, [DOI:10.1073/pnas.0907610106](https://doi.org/10.1073/pnas.0907610106)

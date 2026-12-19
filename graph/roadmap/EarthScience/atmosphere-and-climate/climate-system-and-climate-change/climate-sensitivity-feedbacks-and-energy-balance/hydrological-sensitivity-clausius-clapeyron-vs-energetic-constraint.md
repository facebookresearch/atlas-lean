# Energetic constraint on global-mean hydrological sensitivity and convective slowdown

In steady state, latent heating by global-mean precipitation is balanced by atmospheric radiative cooling minus surface sensible heating, so precipitation changes are set by energetics rather than by moisture; whenever precipitation rises by a smaller factor than boundary-layer humidity, a full-rain-out proxy for the convective mass exchange must weaken.

Let $P > 0$ be the global-mean precipitation mass flux ($\mathrm{kg\,m^{-2}\,s^{-1}}$), $L_v > 0$ the latent heat of vaporization (taken constant; freezing and melting neglected), $Q > 0$ the global-mean net radiative cooling of the atmospheric column ($\mathrm{W\,m^{-2}}$), and $H_{\mathrm{sens}}$ the global-mean surface sensible heat flux into the atmosphere. Assume a steady state with no storage of atmospheric energy, water vapour or condensate, so that global-mean evaporation equals $P$ and the column energy budget reads

$$
L_v P = Q - H_{\mathrm{sens}} .
$$

Let $q_b > 0$ be a representative boundary-layer specific humidity and define the convective mass-exchange proxy $M = P/q_b$: the upward mass flux that would be needed if ascending air lost all its boundary-layer moisture to precipitation. If, in an idealized single-exchange budget, air instead leaves the convective region with specific humidity $q_{\mathrm{out}}$, $0 \le q_{\mathrm{out}} < q_b$, the exchange is $M_{\mathrm{tr}} = P/(q_b - q_{\mathrm{out}}) = M/f_r$ with rain-out fraction $f_r = 1 - q_{\mathrm{out}}/q_b \in (0, 1]$. An unchanged $f_r$ is sufficient for $M_{\mathrm{tr}}$ to change by the same factor as $M$, but not necessary for a slowdown: a decrease of $M$ together with an increase of $f_r$ also slows $M_{\mathrm{tr}}$. Compare two steady climates in which $q_b$ is controlled by positive temperatures $T_0 < T_1$, denoting changes by $\Delta$.

**Theorem.** Then the precipitation change is fixed by the energy budget,

$$
\frac{P_1}{P_0} = 1 + \frac{\Delta Q - \Delta H_{\mathrm{sens}}}{Q_0 - H_{\mathrm{sens},0}}, \qquad \ln\frac{M_1}{M_0} = \ln\frac{P_1}{P_0} - \ln\frac{q_{b,1}}{q_{b,0}} ,
$$

so $M_1 < M_0$ if and only if $P_1/P_0 < q_{b,1}/q_{b,0}$. If, in addition, the dilute limit holds at fixed pressure and fixed relative humidity, so that $q_b$ is proportional to a saturation vapour pressure obeying the [Clausius–Clapeyron law](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md) with constant $L_v$ and vapour gas constant $R_v > 0$, then

$$
\frac{q_{b,1}}{q_{b,0}} = \exp\!\left(\frac{L_v}{R_v}\,\frac{\Delta T}{T_0 T_1}\right) > 1 + \frac{L_v\,\Delta T}{R_v T_0 T_1},
$$

and the proxy weakens whenever $\Delta Q - \Delta H_{\mathrm{sens}} \le (Q_0 - H_{\mathrm{sens},0})\,L_v\Delta T/(R_v T_0 T_1)$. To first order in $\Delta T$, the fractional humidity increase is $\alpha\,\Delta T$ with $\alpha = L_v/(R_v T_0^2)$, about $6.5\%$ per kelvin at $T_0 = 288\,\mathrm{K}$, and $\Delta M/M = \Delta P/P - \alpha\Delta T$.

Interpretation: Held and Soden report roughly $2\%$ per kelvin for global-mean precipitation against roughly $7\%$ per kelvin for column water vapour in the models they analyzed, and read the gap as a slowdown of the convective circulation. Those percentages refer to the column-water diagnostic; column water does not determine $q_b$ (upper layers can supply its increase while $q_b$ stays fixed), so the boundary-layer proxy decreases only when $q_b$ itself rises by a larger factor than $P$, as it does under the fixed-relative-humidity Clausius–Clapeyron scaling above. Changes in $Q$ include the rapid response to radiative forcing (for example, added carbon dioxide reduces atmospheric cooling before any warming), so hydrological sensitivity depends on the forcing agent as well as on $\Delta T$; the moisture response itself enters through [water-vapor and lapse-rate feedbacks](../../radiative-convective-equilibrium/water-vapor-lapse-rate-compensation.md) on $Q$.

Proof sketch: divide the two steady budgets; the identity for $M$ is the logarithm of $M = P/q_b$. At constant relative humidity and pressure, $q_b$ is proportional to $e_s(T)$ in the dilute limit, and integrating Clausius–Clapeyron gives the exponential ratio; $e^y > 1 + y$ for $y > 0$ gives the sufficient condition.

## Depends on

- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Water-vapor and lapse-rate feedback compensation at constant relative humidity](../../radiative-convective-equilibrium/water-vapor-lapse-rate-compensation.md)

## Proof depends on

- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Sources

- M. R. Allen and W. J. Ingram, Constraints on future changes in climate and the hydrologic cycle, Nature 419 (2002), 224–232, [DOI:10.1038/nature01092](https://doi.org/10.1038/nature01092)
- I. M. Held and B. J. Soden, Robust Responses of the Hydrological Cycle to Global Warming, J. Climate 19 (2006), 5686–5699, [DOI:10.1175/JCLI3990.1](https://doi.org/10.1175/JCLI3990.1)

# Held–Soden thermodynamic scaling of net precipitation minus evaporation

If the atmospheric circulation and the mass-integration domain are unchanged and lower-tropospheric humidity rises by the same fraction everywhere, as Clausius–Clapeyron implies at fixed relative humidity, then net precipitation minus evaporation is multiplied by that fraction: under warming, regions of net precipitation get wetter and regions of net evaporation drier.

Let the steady, time-mean column water budget at every horizontal location be $P - E = -\nabla\cdot\mathbf{Q}$, where $P$ and $E$ are precipitation and evaporation mass fluxes ($\mathrm{kg\,m^{-2}\,s^{-1}}$) and $\mathbf{Q} = \int_0^{p_s} q\,\mathbf{v}\,dp/g$ is the vertically integrated horizontal moisture flux, with specific humidity $q$, horizontal wind $\mathbf{v}$, gravity $g > 0$ and surface pressure $p_s$. Consider a warming $\Delta T > 0$ and assume:

- the surface pressure field $p_s$, hence the mass-integration domain, is unchanged;
- the flow is unchanged: either the winds are fixed, or the joint transport statistics are fixed so that time-mean fluxes $\overline{q\mathbf{v}}$ change only through the humidity factor;
- the perturbed humidity is an exact multiple of the baseline, $q_1 = (1 + \kappa)\,q_0$ at every point of the integration domain, with a factor $\kappa(x, y)$ independent of pressure and time and continuously differentiable horizontally, and the baseline flux $\mathbf{Q}$ is continuously differentiable;
- at unchanged relative humidity the [Clausius–Clapeyron derivative](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md) gives $\kappa = \alpha\,\Delta T + O(\Delta T^2)$, with $\alpha = L_v/(R_v T^2)$ evaluated at a representative lower-tropospheric temperature $T > 0$.

**Theorem.** Then, exactly,

$$
\Delta\mathbf{Q} = \kappa\,\mathbf{Q}, \qquad \Delta(P - E) = -\nabla\cdot\Delta\mathbf{Q} = \kappa\,(P - E) - \mathbf{Q}\cdot\nabla\kappa,
$$

and if $\kappa$ is also horizontally uniform, $\Delta(P - E) = \kappa\,(P - E)$, with $\kappa = \alpha\,\Delta T$ to first order. In that case the change in $P - E$ has the sign of $P - E$ itself: positive where precipitation exceeds evaporation (deep tropics, midlatitude storm tracks) and negative where evaporation dominates (subtropical oceans), with fractional amplification $\kappa \approx \alpha\,\Delta T$, about $6.5\%$ per kelvin at $T = 288\,\mathrm{K}$.

Proof sketch: with $p_s$ and the flow fixed, $\Delta\mathbf{Q} = \int_0^{p_s}\kappa\,q_0\,\mathbf{v}\,dp/g = \kappa\int_0^{p_s}q_0\,\mathbf{v}\,dp/g$ because $\kappa$ does not depend on pressure. Both factors are continuously differentiable, so taking the divergence with the product rule and using the steady budget gives the general formula, and the gradient term vanishes for a uniform factor. Only a first-order humidity law, without the exact multiplicative form or a matching first-order bound on horizontal derivatives, would not justify differentiating its remainder. If $p_s$ changed, the endpoint term $q(p_s)\mathbf{v}(p_s)\Delta p_s/g$ would add to $\Delta\mathbf{Q}$ even without any change of humidity or wind.

Scope: the scaling constrains the redistribution of water, not its global intensity. The global mean of $P - E$ is zero in steady state, but that does not fix global $P$ or $E$ separately; their increase is limited by the [energetic constraint](hydrological-sensitivity-clausius-clapeyron-vs-energetic-constraint.md) to a much smaller fractional rate. The sign rule concerns the net balance $P - E$, not precipitation itself, and fails where relative humidity changes (notably over land) or the circulation shifts. Held and Soden find the scaling holds well in the zonal mean of comprehensive models.

## Depends on

- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Energetic constraint on global-mean hydrological sensitivity and convective slowdown](hydrological-sensitivity-clausius-clapeyron-vs-energetic-constraint.md)

## Proof depends on

- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Sources

- I. M. Held and B. J. Soden, Robust Responses of the Hydrological Cycle to Global Warming, J. Climate 19 (2006), 5686–5699, [DOI:10.1175/JCLI3990.1](https://doi.org/10.1175/JCLI3990.1)

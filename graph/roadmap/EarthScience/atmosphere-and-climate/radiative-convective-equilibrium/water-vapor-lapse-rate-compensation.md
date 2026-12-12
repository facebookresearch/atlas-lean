# Water-vapor and lapse-rate feedback compensation at constant relative humidity

Under constant relative humidity, warming an upper-tropospheric layer increases both outgoing longwave emission and water-vapor greenhouse opacity, so the upper-tropospheric warming factor enters the lapse-rate and water-vapor feedbacks with opposite signs and partially cancels in their sum.

Consider a vertical column with surface temperature $T_s > 0$, upper-tropospheric temperature perturbation $\delta T_u = \gamma\,\delta T_s$ (with amplification factor $\gamma > 0$), and constant relative humidity $H \in (0, 1]$, so that specific humidity $q_u$ scales with saturation vapor pressure $e_s(T_u)$ governed by the [Clausius–Clapeyron derivative](../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md), $\delta \ln q_u = \alpha_u\,\delta T_u$ with $\alpha_u = L_v/(R_v T_u^2) > 0$. Let the outgoing longwave radiation sensitivities to upper-tropospheric temperature and log-humidity be $K_T = \partial\,\mathrm{OLR}/\partial T_u > 0$ and $K_q = -\partial\,\mathrm{OLR}/\partial \ln q_u > 0$, respectively.

In the [linear climate feedback decomposition](linear-climate-feedback-decomposition.md) relative to a vertically uniform warming ($\gamma = 1$), the lapse-rate feedback $\lambda_{\mathrm{lr}}$ and water-vapor feedback $\lambda_{\mathrm{wv}}$ satisfy

$$
\lambda_{\mathrm{lr}} = -K_T(\gamma - 1), \qquad \lambda_{\mathrm{wv}} = K_q \alpha_u \gamma,
$$

and their combined sensitivity to variations in the upper-tropospheric amplification factor $\gamma$ is

$$
\frac{\partial(\lambda_{\mathrm{wv}} + \lambda_{\mathrm{lr}})}{\partial\gamma} = K_q \alpha_u - K_T.
$$

Therefore, if $0 < K_q \alpha_u < 2 K_T$, then $|K_q \alpha_u - K_T| < K_T$: the combined water-vapor-plus-lapse-rate feedback is strictly less sensitive to variations in $\gamma$ than the lapse-rate feedback alone. In terrestrial radiative-kernel calculations across coupled climate models, $K_q \alpha_u$ and $K_T$ have comparable magnitudes inside this band, explaining why inter-model spread in $\lambda_{\mathrm{wv}} + \lambda_{\mathrm{lr}}$ is markedly smaller than the spread in either component separately.

## Depends on

- [Linear climate feedback decomposition and feedback gain](linear-climate-feedback-decomposition.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Proof depends on

- [Linear climate feedback decomposition and feedback gain](linear-climate-feedback-decomposition.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Sources

- B. J. Soden and I. M. Held, *An assessment of climate feedbacks in coupled ocean–atmosphere models*, J. Climate 19(14) (2006), 3354–3360, Section 3, [DOI:10.1175/JCLI3799.1](https://doi.org/10.1175/JCLI3799.1).
- I. M. Held and K. M. Shell, *Using relative humidity as a state variable in climate feedback analysis*, J. Climate 25(8) (2012), 2578–2582, [DOI:10.1175/JCLI-D-11-00721.1](https://doi.org/10.1175/JCLI-D-11-00721.1).

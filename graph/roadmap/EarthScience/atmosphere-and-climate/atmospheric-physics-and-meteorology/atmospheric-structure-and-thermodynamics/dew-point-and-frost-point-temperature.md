# Dew-point temperature and constant-mixing-ratio dew-point lapse rate

The dew-point temperature $T_d$ of air with vapor pressure $0 < e < e_\infty$ is defined by $e_s(T_d) = e$; during unsaturated hydrostatic ascent at constant positive mixing ratio it falls at $\Gamma_{\mathrm{dew}} = (R_v T_d^2/L_v)\,g/(R_d T_{v,e})$, with $T_{v,e}$ the environmental virtual temperature.

Let $L_v, R_v, R_d, g > 0$, let $T_0 > 0$ be a reference temperature with $e_{s0} = e_s(T_0) > 0$, and take the Clausius–Clapeyron [saturation vapor pressure](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md) over liquid water

$$
e_s(T) = e_{s0} \exp\!\left(\frac{L_v}{R_v}\left(\frac{1}{T_0} - \frac{1}{T}\right)\right), \qquad T > 0,
$$

continuous and strictly increasing from $0$ (as $T \to 0^{+}$) toward $e_{\infty} = e_{s0}\exp(L_v/(R_v T_0))$ (as $T \to \infty$).

**Dew point.** For a vapor pressure $e \in (0, e_{\infty})$, the dew-point temperature is defined as the unique $T_d > 0$ with $e_s(T_d) = e$, explicitly

$$
T_d = \left(\frac{1}{T_0} - \frac{R_v}{L_v}\ln\frac{e}{e_{s0}}\right)^{-1},
$$

where the bracket is positive because $0 < e < e_{\infty}$. By strict monotonicity, $e \le e_s(T)$ exactly when $T_d \le T$: for unsaturated or saturated air the dew-point depression $T - T_d \ge 0$ measures subsaturation and vanishes exactly at saturation, while supersaturated air has $T - T_d < 0$.

**Frost point.** Let $e_{si}(T) = e_{t}\exp((L_s/R_v)(1/T_t - 1/T))$ be the ice saturation curve anchored at the triple point $T_t > 0$, with $e_t = e_s(T_t)$ and latent heat of sublimation $L_s > 0$. For $0 < e \le e_t$, the frost point is defined as the unique $T_f \in (0, T_t]$ with $e_{si}(T_f) = e$.

**Dew-point lapse rate.** Let a parcel rise with constant water-vapor [mixing ratio](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md) $r > 0$, so $e = r p/(\varepsilon + r)$ with $\varepsilon = R_d/R_v$, through a moist hydrostatic environment $dp/dz = -g p/(R_d T_{v,e})$ with environmental virtual temperature $T_{v,e} > 0$, and suppose $e(z) \in (0, e_\infty)$ along the ascent. Because $e$ is proportional to $p$ at fixed $r$, $d\ln e/dz = d\ln p/dz = -g/(R_d T_{v,e})$. Differentiating $e_s(T_d(z)) = e(z)$ with the [Clausius–Clapeyron derivative](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md) $de_s/dT = L_v e_s/(R_v T^2)$ gives the dew-point lapse rate

$$
\Gamma_{\mathrm{dew}} = -\frac{dT_d}{dz} = \frac{R_v T_d^2}{L_v}\,\frac{g}{R_d T_{v,e}} > 0 .
$$

Replacing $T_{v,e}$ by the parcel temperature $T$ gives the common textbook form, which is exact under the additional approximation of dry-density hydrostatics at the parcel temperature. Near $T_{v,e} = T_d = 283\ \mathrm{K}$, with $L_v = 2.5 \times 10^6\ \mathrm{J\,kg^{-1}}$, $R_v = 461.5$ and $R_d = 287\ \mathrm{J\,kg^{-1}\,K^{-1}}$, the rate is about $1.8\ \mathrm{K\,km^{-1}}$.

## Depends on

- [Saturation vapour pressure strictly increases with temperature](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Saturation mixing ratio, specific humidity, and virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md)

## Proof depends on

- [Saturation vapour pressure strictly increases with temperature](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Saturation mixing ratio, specific humidity, and virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md)

## Sources

- C. F. Bohren and B. A. Albrecht, Atmospheric Thermodynamics, Oxford University Press (1998), Section 5.4, [OUP](https://global.oup.com/academic/product/atmospheric-thermodynamics-9780195099041)
- R. R. Rogers and M. K. Yau, A Short Course in Cloud Physics, 3rd ed., Pergamon Press (1989), Chapter 2

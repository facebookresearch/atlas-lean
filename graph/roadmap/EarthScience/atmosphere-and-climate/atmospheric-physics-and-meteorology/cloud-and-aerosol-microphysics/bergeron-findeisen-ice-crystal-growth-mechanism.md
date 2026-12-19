# Wegener–Bergeron–Findeisen mixed-phase ice-crystal growth

**Theorem.** Below the triple point $T_0$, with constant latent heats, $e_{sw}(T)/e_{si}(T) = \exp((L_f/R_v)(1/T - 1/T_0)) > 1$; so whenever $e_{si}(T) < e < e_{sw}(T)$, flat ice surfaces gain mass by deposition while flat pure-water surfaces lose mass by evaporation.

Let $R_v > 0$, let $L_v > 0$ and $L_s = L_v + L_f$ be the constant latent heats of vaporization and sublimation, with latent heat of fusion $L_f > 0$, and let $T_0 > 0$ be the triple-point temperature, where $e_{sw}(T_0) = e_{si}(T_0) = e_0 > 0$. Assume both saturation curves are positive and obey the [Clausius–Clapeyron equation](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md) $de_{sw}/dT = L_v e_{sw}/(R_v T^2)$ and $de_{si}/dT = L_s e_{si}/(R_v T^2)$ on $(0, T_0]$. Treat droplets and crystals as flat interfaces without solute, at the ambient temperature.

**Statement.** For every $T \in (0, T_0]$,

$$
\ln\frac{e_{sw}(T)}{e_{si}(T)} = \frac{L_f}{R_v}\left(\frac{1}{T} - \frac{1}{T_0}\right) \ge 0,
$$

with equality only at $T = T_0$, and the ratio $e_{sw}/e_{si}$ is strictly decreasing in $T$, so the excess grows with supercooling. Fix $T < T_0$ and an ambient vapor pressure $e$. Ice grows by deposition exactly when $e > e_{si}(T)$, and liquid evaporates exactly when $e < e_{sw}(T)$. Hence:

- for $e_{si}(T) < e < e_{sw}(T)$, ice grows while liquid evaporates, which transfers vapor from droplets to crystals;
- at liquid saturation $e = e_{sw}(T)$, liquid is in equilibrium and ice grows with supersaturation $e_{sw}/e_{si} - 1 > 0$;
- for $e > e_{sw}(T)$, both phases grow.

**Proof.** The [integrated Clausius–Clapeyron equation](../../../not-yet-classified/integrated-clausius-clapeyron/integrated-clausius-clapeyron.md) on $[T, T_0]$ gives $\ln(e_0/e_{sw}(T)) = -(L_v/R_v)(1/T_0 - 1/T)$ and the same with $L_s$ for ice. Subtracting, $\ln(e_{sw}/e_{si}) = ((L_s - L_v)/R_v)(1/T - 1/T_0)$, and $1/T - 1/T_0 > 0$ for $T < T_0$. The growth signs are the signs of $e - e_{si}$ and $e - e_{sw}$.

At $T = 258.15\ \mathrm{K}$ ($-15\ {}^\circ\mathrm{C}$), with $L_f = 3.34 \times 10^5\ \mathrm{J\,kg^{-1}}$ and $R_v = 461.5\ \mathrm{J\,kg^{-1}\,K^{-1}}$, the formula gives an ice supersaturation of about $16.7\%$ at water saturation. In a mixed-phase cloud, ice growth draws the vapor pressure below $e_{sw}$, entering the first regime; this drives the Wegener–Bergeron–Findeisen process.

## Depends on

- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Integrated Clausius-Clapeyron equation](../../../not-yet-classified/integrated-clausius-clapeyron/integrated-clausius-clapeyron.md)

## Proof depends on

- [Integrated Clausius-Clapeyron equation](../../../not-yet-classified/integrated-clausius-clapeyron/integrated-clausius-clapeyron.md)

## Sources

- R. R. Rogers and M. K. Yau, A Short Course in Cloud Physics, 3rd ed., Pergamon Press (1989), Chapter 9
- J. M. Wallace and P. V. Hobbs, Atmospheric Science: An Introductory Survey, 2nd ed., Academic Press (2006), Section 6.5, [DOI:10.1016/C2009-0-00034-8](https://doi.org/10.1016/C2009-0-00034-8)

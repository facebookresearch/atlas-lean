# Priestley–Taylor equilibrium evaporation and temperature monotonicity

**Theorem.** Over a wet surface under saturated air ($r_s = 0$, $e_a = e_s(T_a)$), the Penman–Monteith equation reduces to equilibrium evaporation $\lambda E_{\mathrm{eq}} = (\Delta/(\Delta + \gamma))(R_n - G)$; with $c_p$, $L_v$, $\varepsilon$ and pressure fixed, the fraction $\Delta/(\Delta + \gamma)$ strictly increases with temperature on $0 < T < L_v/(2R_v)$.

Let the hypotheses of the [Penman–Monteith combination equation](penman-monteith-combination-equation.md) hold with $r_s = 0$ and zero vapor pressure deficit, $D = e_s(T_a) - e_a = 0$. Let the saturation vapor pressure follow the Clausius–Clapeyron law with constant $L_v > 0$ and $R_v > 0$, so $\Delta(T) = de_s/dT = L_v e_s(T)/(R_v T^2)$ ([Clausius–Clapeyron derivative](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)), and hold $c_p$, $L_v$, $\varepsilon$ and the pressure fixed, so $\gamma = c_p p/(\varepsilon L_v) > 0$ is constant.

**Statement.** Under these hypotheses

$$
\lambda E_{\mathrm{eq}} = \frac{\Delta}{\Delta + \gamma}\,(R_n - G),
$$

and in this model $T \mapsto \Delta(T)/(\Delta(T) + \gamma)$, with values in $(0, 1)$, is strictly increasing on $(0, L_v/(2R_v)]$, attains its maximum at $T = L_v/(2R_v)$, and is strictly decreasing on $[L_v/(2R_v), \infty)$.

**Proof.** Setting $D = 0$ and $r_s = 0$ in the Penman–Monteith formula removes the aerodynamic term and leaves $\Delta A/(\Delta + \gamma)$. Next, $\Delta'/\Delta = L_v/(R_v T^2) - 2/T$, which is positive for $T < L_v/(2R_v)$ and negative for $T > L_v/(2R_v)$; and $\Delta/(\Delta + \gamma) = 1/(1 + \gamma/\Delta)$ is a strictly increasing function of $\Delta$. For water, $L_v/(2R_v)$ is about $2700\ \mathrm{K}$, so the increasing branch covers all atmospheric temperatures.

At $20\ {}^\circ\mathrm{C}$ and $101.3\ \mathrm{kPa}$, $\Delta \approx 145\ \mathrm{Pa\,K^{-1}}$ and $\gamma \approx 67\ \mathrm{Pa\,K^{-1}}$, so the equilibrium fraction is about $0.68$. Priestley and Taylor found that evaporation from extensive wet surfaces is well described by $\lambda E = \alpha_{\mathrm{PT}}\,\lambda E_{\mathrm{eq}}$ with the empirical wet-surface coefficient $\alpha_{\mathrm{PT}} \approx 1.26$; this coefficient is an observational fit, not a consequence of the saturated-air reduction.

## Depends on

- [Penman–Monteith combination equation for evapotranspiration](penman-monteith-combination-equation.md)

## Proof depends on

- [Penman–Monteith combination equation for evapotranspiration](penman-monteith-combination-equation.md)
- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)

## Sources

- C. H. B. Priestley and R. J. Taylor, On the assessment of surface heat flux and evaporation using large-scale parameters, Mon. Wea. Rev. 100 (1972), 81–92, [DOI:10.1175/1520-0493(1972)100<0081:OTAOSH>2.3.CO;2](https://doi.org/10.1175/1520-0493%281972%29100%3C0081:OTAOSH%3E2.3.CO;2)
- W. Brutsaert, Hydrology: An Introduction, Cambridge University Press (2005), Section 4.3, [DOI:10.1017/CBO9780511808470](https://doi.org/10.1017/CBO9780511808470)

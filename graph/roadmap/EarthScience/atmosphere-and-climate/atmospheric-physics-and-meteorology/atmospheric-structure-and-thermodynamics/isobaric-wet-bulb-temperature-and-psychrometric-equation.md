# Isobaric wet-bulb temperature and psychrometric equation

**Theorem.** Isobaric adiabatic evaporation into air brings it to saturation at exactly one temperature, the isobaric wet-bulb temperature $T_w$, with $T_d \le T_w \le T$ and $T_d < T_w < T$ for unsaturated air; in the dilute approximation this gives the psychrometric equation $e = e_s(T_w) - \gamma(p)\,(T - T_w)$.

Let $p > 0$, $c_p > 0$, $L_v > 0$ and $\varepsilon \in (0, 1)$ be fixed, and let $r_s(T', p) = \varepsilon e_s(T')/(p - e_s(T'))$ be the [saturation mixing ratio](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md), continuous and strictly increasing in $T'$ on the temperatures where $e_s(T') < p$, extended by continuity with $e_s(0) = r_s(0, p) = 0$. Consider air at temperature $T > 0$ with $e_s(T) < p$ and vapor mixing ratio $r \in [0, r_s(T, p)]$, with dew point $T_d \in [0, T]$ defined by $r_s(T_d, p) = r$ ([dew point](dew-point-and-frost-point-temperature.md)), so $T_d = 0$ when $r = 0$.

**Wet-bulb temperature.** Liquid water evaporates into the air at constant pressure, with no heat exchange, until saturation. Neglecting the heat capacities of vapor and liquid and holding $L_v$ constant, enthalpy conservation reads $c_p (T - T_w) = L_v (r_s(T_w, p) - r)$. The function

$$
F(T') = c_p (T - T') - L_v \bigl(r_s(T', p) - r\bigr)
$$

is continuous and strictly decreasing on $[T_d, T]$, with $F(T_d) = c_p (T - T_d) \ge 0$ and $F(T) = -L_v (r_s(T, p) - r) \le 0$. Hence $F$ has exactly one zero $T_w \in [T_d, T]$, and $T_w > 0$ because $F(0^{+}) = c_p T + L_v r > 0$ when $T_d = 0$. Moreover $T_w = T$ exactly when the air is saturated, and for unsaturated air both endpoint values are strictly signed, so $T_d < T_w < T$.

**Psychrometric equation.** In the dilute approximation $r \approx \varepsilon e/p$ and $r_s(T_w, p) \approx \varepsilon e_s(T_w)/p$, the balance becomes

$$
e = e_s(T_w) - \gamma(p)\,(T - T_w), \qquad \gamma(p) = \frac{c_p\,p}{\varepsilon L_v}.
$$

At $p = 1000\ \mathrm{hPa}$, with $c_p = 1004\ \mathrm{J\,kg^{-1}\,K^{-1}}$, $\varepsilon = 0.622$ and $L_v = 2.5 \times 10^6\ \mathrm{J\,kg^{-1}}$, $\gamma \approx 0.65\ \mathrm{hPa\,K^{-1}}$. This thermodynamic, isobaric wet-bulb temperature differs in general from the diagram wet-bulb temperature read off a pseudoadiabat and from the reading of a particular psychrometer, whose coefficient depends on ventilation.

## Depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md)
- [Dew-point temperature and constant-mixing-ratio dew-point lapse rate](dew-point-and-frost-point-temperature.md)

## Proof depends on

- [Saturation vapour pressure strictly increases with temperature](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md)
- [Saturation mixing ratio, specific humidity, and virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md)

## Sources

- C. F. Bohren and B. A. Albrecht, Atmospheric Thermodynamics, Oxford University Press (1998), Section 6.2, [OUP](https://global.oup.com/academic/product/atmospheric-thermodynamics-9780195099041)
- K. A. Emanuel, Atmospheric Convection, Oxford University Press (1994), Section 4.4, [OUP](https://global.oup.com/academic/product/atmospheric-convection-9780195066302)
- H. R. Pruppacher and J. D. Klett, Microphysics of Clouds and Precipitation, 2nd ed., Springer (2010), Section 12.4, [DOI:10.1007/978-0-306-48100-0](https://doi.org/10.1007/978-0-306-48100-0)

# Penman–Monteith combination equation for evapotranspiration

**Theorem.** Eliminating the unknown surface temperature between the surface energy balance and resistance flux laws, with the saturation vapor pressure linearized about air temperature, gives the Penman–Monteith latent heat flux $\lambda E = (\Delta A + \rho c_p D/r_a)/(\Delta + \gamma(1 + r_s/r_a))$, which reduces to Penman's open-water formula when $r_s = 0$.

**Setting.** Let $A = R_n - G$ be the available energy and assume the [surface energy balance](surface-energy-balance-and-bowen-ratio.md) $A = H + \lambda E$. With air temperature $T_a > 0$, vapor pressure $e_a$, surface temperature $T_s$, a common aerodynamic resistance $r_a > 0$ for heat and vapor (for instance $1/(C_H U)$ from the [bulk formulas](bulk-aerodynamic-transfer-formulas.md)) and a surface (stomatal) resistance $r_s \ge 0$, assume

$$
H = \frac{\rho c_p (T_s - T_a)}{r_a}, \qquad \lambda E = \frac{\rho c_p}{\gamma}\,\frac{e_s(T_s) - e_a}{r_a + r_s},
$$

with air density $\rho > 0$, specific heat $c_p > 0$ and psychrometric constant $\gamma = c_p p/(\varepsilon L_v) > 0$. The latent law uses the dilute conversion $q \approx \varepsilon e/p$ and assumes vapor at the evaporating sites saturated at $T_s$, leaving through $r_s$ and $r_a$ in series. Linearize the saturation vapor pressure, $e_s(T_s) = e_s(T_a) + \Delta\,(T_s - T_a)$ with $\Delta = de_s/dT$ at $T_a$, positive by the [Clausius–Clapeyron derivative](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md), and write $D = e_s(T_a) - e_a$ for the vapor pressure deficit.

**Statement.** Under these hypotheses $\Delta + \gamma(1 + r_s/r_a) > 0$ and

$$
\lambda E = \frac{\Delta A + \rho c_p D/r_a}{\Delta + \gamma\,(1 + r_s/r_a)} .
$$

For a wet surface, $r_s = 0$, this is Penman's equation $\lambda E = (\Delta A + \rho c_p D/r_a)/(\Delta + \gamma)$.

**Proof.** Write $x = T_s - T_a$. The energy balance gives $x = r_a(A - \lambda E)/(\rho c_p)$. Substituting the linearized $e_s(T_s)$ into the latent flux law and multiplying by $\gamma(r_a + r_s)/(\rho c_p)$ gives $\lambda E\,\gamma(r_a + r_s)/(\rho c_p) = D + \Delta r_a(A - \lambda E)/(\rho c_p)$. Multiplying by $\rho c_p/r_a$ and collecting $\lambda E$ gives the formula.

The result is exact in the linearized model. For the Clausius–Clapeyron saturation curve, which is $C^2$ for $T > 0$, Taylor's theorem bounds the linearization error by a constant times $(T_s - T_a)^2$ on any compact temperature range. The numerator's first term is the radiative (energy-limited) contribution and the second the aerodynamic (deficit-driven) one.

## Depends on

- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Surface energy balance and Bowen ratio flux partitioning](surface-energy-balance-and-bowen-ratio.md)
- [Bulk aerodynamic transfer formulas for momentum, heat, and moisture](bulk-aerodynamic-transfer-formulas.md)

## Proof depends on

- [Clausius–Clapeyron derivative of saturation vapour pressure](../../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Surface energy balance and Bowen ratio flux partitioning](surface-energy-balance-and-bowen-ratio.md)

## Sources

- H. L. Penman, Natural evaporation from open water, bare soil and grass, Proc. Roy. Soc. A 193 (1948), 120–145, [DOI:10.1098/rspa.1948.0037](https://doi.org/10.1098/rspa.1948.0037)
- J. L. Monteith, Evaporation and environment, Symp. Soc. Exp. Biol. 19 (1965), 205–234

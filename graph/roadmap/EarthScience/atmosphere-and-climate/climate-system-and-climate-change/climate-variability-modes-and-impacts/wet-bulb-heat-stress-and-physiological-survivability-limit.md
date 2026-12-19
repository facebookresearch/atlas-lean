# Sherwood–Huber wet-bulb temperature bound on passive human thermoregulation

A fully wetted skin at temperature $T_{\mathrm{sk}}$ exchanging sensible and latent heat with the air through transfer coefficients obeying the Lewis relation, radiation neglected, loses heat if and only if the ambient wet-bulb temperature is below $T_{\mathrm{sk}}$, whatever the wind speed; this gives a necessary condition for passive heat dissipation.

Let air at pressure $p > 0$ have temperature $T_a > 0$ with $p > e_s(T_a)$ and specific humidity $q_a \in [0, q_s(T_a, p)]$, where $q_s(T, p)$ is the [saturation specific humidity](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md), defined for $p > e_s(T)$, continuous in $T$, and tending to $0$ as $T \to 0^+$ (as $e_s$ does). Let $c_p > 0$ and $L_v > 0$ be constants. The idealized (psychrometric) thermodynamic wet-bulb temperature $T_w$ is defined as the solution of

$$
c_p\,(T_a - T_w) = L_v\,\bigl(q_s(T_w, p) - q_a\bigr) .
$$

Consider skin of temperature $T_{\mathrm{sk}} > 0$, with $p > e_s(T_{\mathrm{sk}})$, fully wetted by sweat, in wind of speed $V > 0$. Assume bulk transfer laws with equal exchange coefficients for heat and moisture (Lewis number one), so the sensible and latent heat losses per unit area are $\rho C V c_p(T_{\mathrm{sk}} - T_a)$ and $\rho C V L_v\bigl(q_s(T_{\mathrm{sk}}, p) - q_a\bigr)$ with air density $\rho > 0$ and exchange coefficient $C > 0$. Radiative exchange is neglected; with a nonzero net radiative gain or loss the zero-heat-loss threshold is no longer the ambient wet bulb, and replacing $T_a$ by an operative temperature changes the diagnostic.

**Theorem.** Then $T_w$ exists, is unique and satisfies $T_w \le T_a$, with equality if and only if the air is saturated. The total heat loss of the skin is

$$
Q_{\mathrm{loss}} = \rho C V\left[c_p\,(T_{\mathrm{sk}} - T_w) + L_v\bigl(q_s(T_{\mathrm{sk}}, p) - q_s(T_w, p)\bigr)\right],
$$

so $Q_{\mathrm{loss}} > 0$ if and only if $T_w < T_{\mathrm{sk}}$, and $Q_{\mathrm{loss}} = 0$ if and only if $T_w = T_{\mathrm{sk}}$. In particular, a body producing metabolic heat at a rate $Q_{\mathrm{met}} > 0$ per unit skin area can reach a steady state with skin temperature $T_{\mathrm{sk}}$ only if $T_w < T_{\mathrm{sk}}$, for every $V > 0$; increasing the wind only scales $Q_{\mathrm{loss}}$ and cannot change its sign.

Proof sketch: since $e_s$ is [strictly increasing](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md) and $q_s = \varepsilon e_s/\bigl(p - (1 - \varepsilon)e_s\bigr)$ is strictly increasing in $e_s$ for $e_s < p$, $q_s(\cdot, p)$ is strictly increasing. The function $G(T) = c_p(T_a - T) - L_v\bigl(q_s(T, p) - q_a\bigr)$ is continuous and strictly decreasing, satisfies $G(T_a) \le 0$, and is positive for small $T > 0$ because $q_s \to 0$; so it has exactly one root $T_w \in (0, T_a]$. Using the defining equation, $c_pT_a + L_vq_a = c_pT_w + L_vq_s(T_w, p)$, and substituting into the sum of the two heat losses gives the bracket, whose two terms have the sign of $T_{\mathrm{sk}} - T_w$.

Interpretation: human skin must stay near $35\,^\circ\mathrm{C}$ for the core to shed metabolic heat, so Sherwood and Huber take $T_w = 35\,^\circ\mathrm{C}$ as an upper limit for sustained survival even for a resting person in shade with unlimited water and wind. The theorem gives only a necessary condition within this model, not a survival temperature for every person or exposure; physiological limits observed in practice are lower, since skin is not fully wetted, radiation and clothing matter, and work raises $Q_{\mathrm{met}}$.

## Depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](../../moist-atmospheric-thermodynamics/saturation-mixing-ratio-and-specific-humidity.md)
- [Saturation vapour pressure strictly increases with temperature](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md)

## Proof depends on

- [Saturation vapour pressure strictly increases with temperature](../../saturation-vapour-pressure/saturation-pressure-strict-mono.md)

## Sources

- S. C. Sherwood and M. Huber, An adaptability limit to climate change due to heat stress, Proc. Natl. Acad. Sci. USA 107 (2010), 9552–9555, [DOI:10.1073/pnas.0913352107](https://doi.org/10.1073/pnas.0913352107)
- J. R. Buzan and M. Huber, Moist Heat Stress on a Hotter Earth, Annu. Rev. Earth Planet. Sci. 48 (2020), 623–655, [DOI:10.1146/annurev-earth-053018-060100](https://doi.org/10.1146/annurev-earth-053018-060100)

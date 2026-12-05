# Rooth three-box interhemispheric thermohaline model

Rooth's three-box model extends Stommel's two-box thermohaline model to a pole-to-pole ocean with southern polar, equatorial, and northern polar boxes coupled by a single interhemispheric overturning loop driven by the north–south density difference.

Let $V_1, V_2, V_3 > 0$ be the volumes of box 1 (southern high-latitude), box 2 (equatorial), and box 3 (northern high-latitude), with salinities $S_1, S_2, S_3$, fixed polar temperatures $T_1, T_3$, reference salinity $S_0 > 0$, linear equation-of-state coefficients $\alpha, \beta > 0$, and hydraulic constant $k > 0$. Let $F_1$ and $F_3$ denote the net surface freshwater fluxes into boxes 1 and 3, balanced by equatorial evaporation $F_2 = -(F_1 + F_3)$ so that total basin salt $V_1 S_1 + V_2 S_2 + V_3 S_3$ is conserved as in [closed overturning salt budgets](../stommel-s-thermohaline-box-model/overturning-total-salt-deriv.md).

The interhemispheric overturning transport is

$$
q = k\bigl[\alpha(T_1 - T_3) + \beta(S_3 - S_1)\bigr] = q_T + k\beta(S_3 - S_1), \qquad q_T := k\alpha(T_1 - T_3),
$$

where $q > 0$ denotes northern sinking (surface flow $1 \to 2 \to 3$, deep return $3 \to 1$) and $q < 0$ denotes southern sinking (surface flow $3 \to 2 \to 1$, deep return $1 \to 3$). With upwind advection, the **Rooth three-box salinity equations** are, for $q \ge 0$,

$$
V_1 \frac{dS_1}{dt} = q(S_3 - S_1) - S_0 F_1, \qquad V_2 \frac{dS_2}{dt} = q(S_1 - S_2) + S_0(F_1 + F_3), \qquad V_3 \frac{dS_3}{dt} = q(S_2 - S_3) - S_0 F_3,
$$

and for $q < 0$, with $|q| = -q$,

$$
V_1 \frac{dS_1}{dt} = |q|(S_2 - S_1) - S_0 F_1, \qquad V_2 \frac{dS_2}{dt} = |q|(S_3 - S_2) + S_0(F_1 + F_3), \qquad V_3 \frac{dS_3}{dt} = |q|(S_1 - S_3) - S_0 F_3.
$$

## Depends on

- [Sign of the Stommel overturning transport](../stommel-s-thermohaline-box-model/stommel-exchange-sign.md)
- [Total salt of the closed overturning loop changes only by forcing](../stommel-s-thermohaline-box-model/overturning-total-salt-deriv.md)
- [Nondimensional reduced dynamics of Stommel's two-box thermohaline model](stommel-thermohaline-reduced-dynamics.md)

## Proof depends on

None.

## Sources

- C. Rooth, *Hydrology and ocean circulation*, Prog. Oceanogr. 11(2) (1982), 131–149, Section 3, [DOI:10.1016/0079-6611(82)90006-4](https://doi.org/10.1016/0079-6611(82)90006-4).
- S. Rahmstorf, *On the freshwater forcing and transport of the Atlantic thermohaline circulation*, Climate Dyn. 12(12) (1996), 799–811, Section 2, [DOI:10.1007/s003820050144](https://doi.org/10.1007/s003820050144).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 21.3, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).

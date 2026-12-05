# Interhemispheric bistability and saddle-node collapse in Rooth's three-box model

In Rooth's three-box interhemispheric ocean model, pole-to-pole overturning admits bistable northern- and southern-sinking states even under symmetric forcing, and under asymmetric freshwater forcing the northern-sinking branch terminates in an exact saddle-node bifurcation at $H_{\mathrm{crit}} = q_T^2/(4k\beta S_0)$.

Consider steady states ($q \neq 0$) of the [Rooth three-box interhemispheric model](rooth-three-box-interhemispheric-model.md) with $k, \beta, S_0 > 0$ and thermal overturning parameter $q_T = k\alpha(T_1 - T_3)$.

**Steady transport relations.** For $q > 0$, steady salinity balance in box 1 forces $S_3 - S_1 = S_0 F_1 / q$, so $q$ satisfies $q^2 - q_T q - k\beta S_0 F_1 = 0$. For $q < 0$, steady salinity balance in box 3 forces $(-q)(S_1 - S_3) = S_0 F_3$, i.e., $S_3 - S_1 = S_0 F_3 / q$, so $q$ satisfies $q^2 - q_T q - k\beta S_0 F_3 = 0$.

**Symmetric pole-to-pole bistability.** When both poles have equal temperatures ($q_T = 0$) and equal positive freshwater import ($F_1 = F_3 = F > 0$), the model admits two symmetric pole-to-pole overturning equilibria of opposite sign (modulo the conserved total basin salt $V_1 S_1 + V_2 S_2 + V_3 S_3$):

$$
q_+ = +\sqrt{k\beta S_0 F} > 0, \qquad q_- = -\sqrt{k\beta S_0 F} < 0.
$$

On the two-dimensional conserved-salt invariant manifold, both $q_+$ and $q_-$ are linearly asymptotically stable for all $V_1, V_2, V_3 > 0$ (having strictly positive Jacobian determinant and strictly negative traces $-q_+(2/V_1 + 1/V_2) < 0$ and $-|q_-|(2/V_3 + 1/V_2) < 0$, respectively).

**Asymmetric saddle-node collapse and stability.** Suppose $q_T > 0$, box 1 experiences net freshwater export $H_1 = -F_1 > 0$, and box 3 experiences freshwater import $F_3 > 0$. On the northern-sinking branch ($q > 0$), equilibria solve $q^2 - q_T q + k\beta S_0 H_1 = 0$. Define the critical freshwater export threshold $H_{\mathrm{crit}} = q_T^2/(4k\beta S_0) > 0$. For $0 < H_1 < H_{\mathrm{crit}}$, there are two northern-sinking equilibria,

$$
q_+ = \frac{q_T + \sqrt{q_T^2 - 4k\beta S_0 H_1}}{2} > \frac{q_T}{2}, \qquad q_u = \frac{q_T - \sqrt{q_T^2 - 4k\beta S_0 H_1}}{2} \in \left(0, \frac{q_T}{2}\right),
$$

at $H_1 = H_{\mathrm{crit}}$ they coalesce in a saddle-node bifurcation at $q = q_T/2$, and for $H_1 > H_{\mathrm{crit}}$ no northern-sinking equilibrium exists. On the two-dimensional conserved-salt manifold, the reduced Jacobian at any northern-sinking equilibrium $q > 0$ has determinant $\frac{V_1 + V_2 + V_3}{V_1 V_2 V_3}\,q(2q - q_T)$ and trace

$$
\operatorname{tr} J(q) = \frac{1}{q}\!\left[k\beta S_0\!\left(\frac{H_1}{V_1} + \frac{F_3}{V_3}\right) - q^2\!\left(\frac{1}{V_1} + \frac{1}{V_2} + \frac{1}{V_3}\right)\right].
$$

Hence $q_u$ has negative determinant and is unconditionally unstable (a saddle), whereas $q_+$ has positive determinant and is linearly asymptotically stable on the conserved-salt manifold if and only if $\operatorname{tr} J(q_+) < 0$, i.e.,

$$
q_+^2\!\left(\frac{1}{V_1} + \frac{1}{V_2} + \frac{1}{V_3}\right) > k\beta S_0\!\left(\frac{H_1}{V_1} + \frac{F_3}{V_3}\right),
$$

losing stability via a Hopf bifurcation when $F_3$ exceeds this threshold (for equal volumes, $3q_+^2 > k\beta S_0(H_1 + F_3)$). Meanwhile, on the southern-sinking branch ($q < 0$), $q^2 - q_T q - k\beta S_0 F_3 = 0$ admits a unique equilibrium

$$
q_- = \frac{q_T - \sqrt{q_T^2 + 4k\beta S_0 F_3}}{2} < 0
$$

which is unconditionally linearly stable on the conserved-salt manifold for all $V_1, V_2, V_3, H_1, F_3 > 0$, yielding asymmetric bistability with $q_+$ whenever $0 < H_1 < H_{\mathrm{crit}}$ and $\operatorname{tr} J(q_+) < 0$.

## Depends on

- [Rooth three-box interhemispheric thermohaline model](rooth-three-box-interhemispheric-model.md)
- [Bistability, saddle-node bifurcation, and hysteresis in Stommel's two-box model](stommel-two-box-bistability-and-hysteresis.md)

## Proof depends on

- [Rooth three-box interhemispheric thermohaline model](rooth-three-box-interhemispheric-model.md)

## Sources

- C. Rooth, *Hydrology and ocean circulation*, Prog. Oceanogr. 11(2) (1982), 131–149, Section 3, [DOI:10.1016/0079-6611(82)90006-4](https://doi.org/10.1016/0079-6611(82)90006-4).
- S. Rahmstorf, *On the freshwater forcing and transport of the Atlantic thermohaline circulation*, Climate Dyn. 12(12) (1996), 799–811, Section 2, [DOI:10.1007/s003820050144](https://doi.org/10.1007/s003820050144).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 21.3, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).

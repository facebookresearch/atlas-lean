# Snowball Earth glaciation and CO2 deglaciation hysteresis thresholds

In the zero-dimensional energy-balance model with a piecewise-linear ice albedo and logarithmic carbon-dioxide forcing, when the albedo contrast exceeds the longwave damping across the transition, escaping a snowball needs carbon dioxide above the glaciation level by an explicit exponential factor.

Let $Q > 0$ be the global-mean insolation (one quarter of the solar constant), $A \in \mathbb{R}$ and $B > 0$ the outgoing longwave coefficients at a reference carbon-dioxide concentration $C_{\mathrm{ref}} > 0$, and let $\alpha(T)$ be the [piecewise-linear ice-albedo profile](../../budyko-sellers-energy-balance/piecewise-linear-ice-albedo-profile.md): $\alpha = \alpha_i$ for $T \le T_i$, $\alpha = \alpha_f$ for $T \ge T_f$, affine in between, with $T_i < T_f$ and $0 \le \alpha_f < \alpha_i \le 1$. Model carbon dioxide at concentration $C > 0$ by the [logarithmic radiative forcing](../../radiative-convective-equilibrium/exponential-band-wing-logarithmic-co2-forcing.md) $k\ln(C/C_{\mathrm{ref}})$ with $k > 0$, which lowers outgoing radiation. For heat capacity $c > 0$, the global-mean temperature obeys

$$
c\,\frac{dT}{dt} = G_C(T) := Q\bigl(1 - \alpha(T)\bigr) - A + k\ln\frac{C}{C_{\mathrm{ref}}} - B\,T .
$$

Define the deglaciation and glaciation thresholds

$$
C_{\mathrm{deg}} = C_{\mathrm{ref}}\exp\!\left(\frac{A + BT_i - Q(1 - \alpha_i)}{k}\right), \qquad C_{\mathrm{gl}} = C_{\mathrm{ref}}\exp\!\left(\frac{A + BT_f - Q(1 - \alpha_f)}{k}\right).
$$

**Theorem.** Assume the gap condition $Q(\alpha_i - \alpha_f) > B(T_f - T_i)$. Then:

**1. Branches.** $G_C$ is continuous and piecewise affine, with slope $-B < 0$ on $(-\infty, T_i)$ and $(T_f, \infty)$ and slope $s_m = Q(\alpha_i - \alpha_f)/(T_f - T_i) - B > 0$ on $(T_i, T_f)$. A snowball equilibrium with $T < T_i$ exists if and only if $C < C_{\mathrm{deg}}$; it is $T_s(C) = \bigl(Q(1 - \alpha_i) - A + k\ln(C/C_{\mathrm{ref}})\bigr)/B$ and is linearly stable. A warm equilibrium with $T > T_f$ exists if and only if $C > C_{\mathrm{gl}}$, and is linearly stable. For $C_{\mathrm{gl}} < C < C_{\mathrm{deg}}$ there is also exactly one equilibrium in $(T_i, T_f)$, which is unstable.

**2. Threshold ratio.**

$$
\frac{C_{\mathrm{deg}}}{C_{\mathrm{gl}}} = \exp\!\left(\frac{Q(\alpha_i - \alpha_f) - B(T_f - T_i)}{k}\right) > 1 .
$$

**3. Hysteresis under quasi-static forcing.** If $C$ is varied slowly enough that the temperature tracks a stable equilibrium, a climate starting on the warm branch stays there while $C$ decreases until $C$ falls to $C_{\mathrm{gl}}$, where the warm equilibrium reaches the corner $T_f$ and disappears for smaller $C$, after which the temperature decreases to the snowball branch; starting on the snowball branch, it stays there while $C$ increases until $C$ reaches $C_{\mathrm{deg}}$, after which it rises to the warm branch. Deglaciation therefore requires carbon dioxide larger than the glaciation level by the factor in item 2.

Proof sketch: $\alpha$ is continuous and affine on each piece, so $G_C$ is continuous with the stated slopes, and the gap condition is $s_m > 0$. On $T < T_i$, $G_C(T) = Q(1 - \alpha_i) - A + k\ln(C/C_{\mathrm{ref}}) - BT$ has the single zero $T_s(C)$, which lies below $T_i$ exactly when $k\ln(C/C_{\mathrm{ref}}) < A + BT_i - Q(1 - \alpha_i)$, that is $C < C_{\mathrm{deg}}$; the warm branch is analogous. Equivalently $G_C(T_i) > 0$ iff $C > C_{\mathrm{deg}}$ and $G_C(T_f) < 0$ iff $C < C_{\mathrm{gl}}$, so for $C_{\mathrm{gl}} < C < C_{\mathrm{deg}}$ one has $G_C(T_i) < 0 < G_C(T_f)$, and the strictly increasing middle piece has exactly one zero. An equilibrium where $G_C$ has slope $-B$ is stable and one with slope $s_m > 0$ is unstable. Dividing the thresholds gives item 2; item 3 follows because, for $C$ just beyond each threshold, only the other stable branch remains and every solution of the scalar equation tends to it monotonically.

Assumptions: the forcing is logarithmic over the whole range of $C$, $A$ and $B$ do not depend on climate state (in a real snowball the dry, cold atmosphere changes the longwave response), and ice cover responds instantaneously. If the gap condition fails, the threshold ratio is at most one and there is no bistable loop. The cited studies (Hoffman and co-authors on the Neoproterozoic record, Pierrehumbert's radiative–convective calculations of a very high deglaciation threshold) motivate this carbon-dioxide-axis specialization rather than state it; the model explains why the deglaciation threshold exceeds the glaciation threshold but does not give its value.

## Depends on

- [Piecewise-linear ice-albedo parameterization](../../budyko-sellers-energy-balance/piecewise-linear-ice-albedo-profile.md)
- [Logarithmic CO2 radiative forcing from exponential absorption band wings](../../radiative-convective-equilibrium/exponential-band-wing-logarithmic-co2-forcing.md)

## Proof depends on

- [Piecewise-linear ice-albedo parameterization](../../budyko-sellers-energy-balance/piecewise-linear-ice-albedo-profile.md)

## Sources

- P. F. Hoffman, A. J. Kaufman, G. P. Halverson, and D. P. Schrag, A Neoproterozoic Snowball Earth, Science 281 (1998), 1342–1346, [DOI:10.1126/science.281.5381.1342](https://doi.org/10.1126/science.281.5381.1342)
- R. T. Pierrehumbert, High levels of atmospheric carbon dioxide necessary for the termination of global glaciation, Nature 429 (2004), 646–649, [DOI:10.1038/nature02640](https://doi.org/10.1038/nature02640)

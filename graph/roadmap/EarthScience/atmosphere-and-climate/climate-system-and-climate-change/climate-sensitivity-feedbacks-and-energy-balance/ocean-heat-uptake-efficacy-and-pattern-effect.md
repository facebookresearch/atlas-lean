# Ocean heat uptake efficacy and effective feedback drift (pattern effect)

The effective feedback parameter of a two-box climate model with deep-ocean heat uptake efficacy is defined as forcing minus top-of-atmosphere imbalance per unit warming; it drifts toward the equilibrium feedback as the deep ocean warms, and exceeds it throughout warming from rest when the efficacy is above one.

**Definition (two-box model with efficacy).** Let $\Delta T(t)$ and $\Delta T_d(t)$ be the surface (upper-ocean) and deep-ocean temperature anomalies, $C, C_d > 0$ their heat capacities per unit area, $\lambda > 0$ the climate feedback parameter, $\gamma > 0$ the heat exchange coefficient between the boxes, and $\varepsilon > 0$ the ocean heat uptake efficacy, which scales the radiative effect of the deep-ocean heat uptake. Under an abrupt forcing $F > 0$ from rest,

$$
C\,\frac{d\Delta T}{dt} = F - \lambda\,\Delta T - \varepsilon\gamma\,(\Delta T - \Delta T_d), \qquad C_d\,\frac{d\Delta T_d}{dt} = \gamma\,(\Delta T - \Delta T_d), \qquad \Delta T(0) = \Delta T_d(0) = 0 .
$$

The net downward top-of-atmosphere imbalance is the total heat uptake $N = C\,d\Delta T/dt + C_d\,d\Delta T_d/dt = F - \lambda\Delta T - (\varepsilon - 1)\gamma(\Delta T - \Delta T_d)$.

**Definition (effective feedback).** For $\Delta T(t) \ne 0$, the effective feedback parameter is

$$
\lambda_{\mathrm{eff}}(t) = \frac{F - N(t)}{\Delta T(t)} = \lambda + (\varepsilon - 1)\,\gamma\left(1 - \frac{\Delta T_d(t)}{\Delta T(t)}\right),
$$

so that $-\lambda_{\mathrm{eff}}(t)$ is the slope of the secant from the forcing intercept $(0, F)$ to the current point in the plane of warming and imbalance. Where $\lambda_{\mathrm{eff}}(t) > 0$, the effective sensitivity is $F_{2\times}/\lambda_{\mathrm{eff}}(t)$. A free-intercept regression over a window of years is a different estimator; a fit with the intercept fixed at $F$ returns a temperature-squared-weighted average of these secant slopes.

**Theorem.** Then, for all $t > 0$, $0 < \Delta T_d(t) < \Delta T(t) < F/\lambda$, and $(\Delta T, \Delta T_d) \to (F/\lambda, F/\lambda)$, the [two-box equilibrium](../../two-box-climate-response/two-box-equilibrium.md), as $t \to \infty$. Hence $\lambda_{\mathrm{eff}}(t) \to \lambda$ as $t \to \infty$ (the time variation of $\lambda_{\mathrm{eff}}$ is the pattern effect); if $\varepsilon > 1$, then $\lambda_{\mathrm{eff}}(t) > \lambda > 0$ and the effective sensitivity is below $F_{2\times}/\lambda$ for every $t > 0$; if $\varepsilon = 1$, then $\lambda_{\mathrm{eff}} \equiv \lambda$; if $\varepsilon < 1$, then $\lambda_{\mathrm{eff}}(t) < \lambda$, and $\lambda_{\mathrm{eff}}(t) > 0$ for all $t > 0$ is guaranteed when $\lambda + (\varepsilon - 1)\gamma \ge 0$ (otherwise $\lambda_{\mathrm{eff}}$ can be zero or negative early, and the effective sensitivity is undefined there).

These follow because the system is linear with Jacobian of trace $-(\lambda + \varepsilon\gamma)/C - \gamma/C_d < 0$ and determinant $\lambda\gamma/(CC_d) > 0$, so its equilibrium is globally asymptotically stable. For the ordering, $d\Delta T/dt = F/C > 0$ at $t = 0$, and $d\Delta T_d/dt = \gamma(\Delta T - \Delta T_d)/C_d > 0$ while $\Delta T > \Delta T_d$. While $\Delta T > \Delta T_d$, $\Delta T$ cannot reach $F/\lambda$, since there $d\Delta T/dt = -\varepsilon\gamma(\Delta T - \Delta T_d)/C < 0$. At a first time with $\Delta T = \Delta T_d < F/\lambda$ one would have $d(\Delta T - \Delta T_d)/dt = (F - \lambda\Delta T)/C > 0$, which is impossible, and the equilibrium itself is not reached in finite time.

Context: Winton, Takahashi and Held introduced efficacy to represent the stronger radiative impact of heat uptake in regions, such as the subpolar oceans, where surface warming is delayed; Geoffroy and co-authors give this two-layer model with efficacy and its imbalance $N$ explicitly. The effective sensitivity inferred from the historical record is therefore not the equilibrium sensitivity, as also seen with [Gregory regression](gregory-regression-for-forcing-and-feedback.md).

## Depends on

- [The two-box equilibrium has both temperatures equal to F/λ](../../two-box-climate-response/two-box-equilibrium.md)

## Proof depends on

- [The two-box equilibrium has both temperatures equal to F/λ](../../two-box-climate-response/two-box-equilibrium.md)

## Sources

- M. Winton, K. Takahashi, and I. M. Held, Importance of Ocean Heat Uptake Efficacy to Transient Climate Change, J. Climate 23 (2010), 2333–2344, [DOI:10.1175/2009JCLI3139.1](https://doi.org/10.1175/2009JCLI3139.1)
- I. M. Held, M. Winton, K. Takahashi, T. Delworth, F. Zeng, and G. K. Vallis, Probing the Fast and Slow Components of Global Warming by Returning Abruptly to Preindustrial Forcing, J. Climate 23 (2010), 2418–2427, [DOI:10.1175/2009JCLI3466.1](https://doi.org/10.1175/2009JCLI3466.1)
- O. Geoffroy, D. Saint-Martin, G. Bellon, A. Voldoire, D. J. L. Olivié, and S. Tytéca, Transient Climate Response in a Two-Layer Energy-Balance Model. Part II: Representation of the Efficacy of Deep-Ocean Heat Uptake and Validation for CMIP5 AOGCMs, J. Climate 26 (2013), 1859–1876, Section 2a, [DOI:10.1175/JCLI-D-12-00196.1](https://doi.org/10.1175/JCLI-D-12-00196.1)

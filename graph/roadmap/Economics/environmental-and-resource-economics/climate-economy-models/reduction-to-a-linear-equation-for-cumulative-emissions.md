# Reduction to a linear equation for cumulative emissions

In the [cumulative-emissions climate–economy model](cumulative-emissions-model-and-hamiltonian-first-order-conditions.md), let $\rho$, $n$, $\eta$, $g$, $\varepsilon$, $\zeta$, $\gamma$, $\phi$ and $\varphi$ be real numbers, put $r = \rho - n + (\eta - 1)g$, and write $\dot f(t)$ for the derivative of a real function $f$ at $t$, taken to be $0$ where $f$ is not differentiable (so $\ddot S$ is the derivative of $\dot S$ in the same sense). Let $\hat c$, $\hat q$, $E$, $S$, $T$, $\lambda_S$ and $\lambda_T$ be real functions on a nonempty open interval on which

$$
\lambda_S = \hat c^{-\eta}\hat q\,(\varphi - \phi E), \qquad \dot\lambda_S = r\lambda_S - \varepsilon\zeta\lambda_T, \qquad \dot S = E,
$$

with $\hat c$, $\hat q$ and $E$ differentiable and $\hat c, \hat q > 0$. Suppose $\varepsilon, \zeta, \gamma, \phi > 0$ and $\rho - n + \varepsilon > 0$. Consider the following conditions on the interval:

- (A1)

    $$
    \lambda_T = \dfrac{\hat c^{-\eta}\hat q\,\gamma T}{\rho - n + \varepsilon}
    $$

- (A2) $T = \dfrac{\varepsilon}{\varepsilon + \vartheta}\,\zeta S$ for a constant $\vartheta > -\varepsilon$;
- (BG) $\dot{\hat c}/\hat c = \dot{\hat q}/\hat q = \tilde g - g$ for a constant $\tilde g$.

Put

$$
a = \rho - n + (\eta - 1)\tilde g, \qquad b = \frac{\varepsilon^2\zeta^2\gamma}{(\rho - n + \varepsilon)(\varepsilon + \vartheta)\phi}, \qquad c = a\,\frac{\varphi}{\phi}.
$$

**Theorem.**

1. Under (A1) alone,

    $$
    -\phi\dot E = \Big(r + \eta\frac{\dot{\hat c}}{\hat c} - \frac{\dot{\hat q}}{\hat q}\Big)(\varphi - \phi E) - \frac{\varepsilon\zeta\gamma T}{\rho - n + \varepsilon}.
    $$

2. Under (A1) and (BG),

    $$
    \dot E = a\Big(E - \frac{\varphi}{\phi}\Big) + \frac{\varepsilon\zeta\gamma T}{(\rho - n + \varepsilon)\phi}.
    $$

3. Under (A1), (A2) and (BG), $b > 0$ and $\dot E = a(E - \varphi/\phi) + bS$, and cumulative emissions satisfy

    $$
    \ddot S = a\dot S + bS - c.
    $$

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Section 2 (the balanced-growth assumption and (11)), and Section 3, Assumptions 1 and 2 and equations (16)–(24), printed pp. 114–115.

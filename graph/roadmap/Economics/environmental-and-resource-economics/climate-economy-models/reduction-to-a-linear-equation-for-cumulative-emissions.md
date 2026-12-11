# Reduction to a linear equation for cumulative emissions

In the [cumulative-emissions climate–economy model](cumulative-emissions-model-and-hamiltonian-first-order-conditions.md), with $r = \rho - n + (\eta - 1)g$, consider an interval on which the first-order conditions hold, so that by that page

$$
\lambda_S = \hat c^{-\eta}\hat q\,(\phi - \varphi E), \qquad \dot\lambda_S = r\lambda_S - \varepsilon\zeta\lambda_T,
$$

with $\hat c$, $\hat q$ and $E$ differentiable and $\hat c, \hat q > 0$. Suppose $\rho - n + \varepsilon > 0$. The source obtains a closed form by three approximations, which this page takes as exact hypotheses on the interval:

- (A1)

    $$
    \lambda_T = \dfrac{\hat c^{-\eta}\hat q\,\gamma T}{\rho - n + \varepsilon}
    $$

    (the source's Assumption 1);

- (A2) $T = \dfrac{\varepsilon}{\varepsilon + \vartheta}\,\zeta S$ for a constant $\vartheta > -\varepsilon$ (the source's Assumption 2, with $\vartheta$ the growth rate of $S$ treated as constant);
- (BG) $\dot{\hat c}/\hat c = \dot{\hat q}/\hat q = \tilde g - g$ for a constant $\tilde g$ (balanced growth: consumption and net output per capita, $\hat c e^{gt}$ and $\hat q e^{gt}$, both grow at the rate $\tilde g$).

Put

$$
a = \rho - n + (\eta - 1)\tilde g, \qquad b = \frac{\varepsilon^2\zeta^2\gamma}{(\rho - n + \varepsilon)(\varepsilon + \vartheta)\varphi}, \qquad c = a\,\frac{\phi}{\varphi}.
$$

**Theorem.**

1. Under (A1) alone,

    $$
    -\varphi\dot E = \Big(r + \eta\frac{\dot{\hat c}}{\hat c} - \frac{\dot{\hat q}}{\hat q}\Big)(\phi - \varphi E) - \frac{\varepsilon\zeta\gamma T}{\rho - n + \varepsilon}.
    $$

2. Under (A1) and (BG),

    $$
    \dot E = a\Big(E - \frac{\phi}{\varphi}\Big) + \frac{\varepsilon\zeta\gamma T}{(\rho - n + \varepsilon)\varphi}.
    $$

3. Under (A1), (A2) and (BG), $b > 0$ and $\dot E = a(E - \phi/\varphi) + bS$. Since $E = \dot S$, cumulative emissions satisfy

    $$
    \ddot S = a\dot S + bS - c.
    $$

**Proof.** *Part 1.* Write $w = \hat c^{-\eta}\hat q > 0$ and $m = \phi - \varphi E$, so that $\lambda_S = wm$, $\dot w = w\,(-\eta\dot{\hat c}/\hat c + \dot{\hat q}/\hat q)$ and $\dot m = -\varphi\dot E$. Then

$$
\dot\lambda_S = w\Big[\Big(-\eta\frac{\dot{\hat c}}{\hat c} + \frac{\dot{\hat q}}{\hat q}\Big)m - \varphi\dot E\Big].
$$

By the costate equation and (A1),

$$
\dot\lambda_S = w\big[rm - \varepsilon\zeta\gamma T/(\rho - n + \varepsilon)\big].
$$

Equating the two expressions and dividing by $w > 0$ gives part 1.

*Part 2.* Under (BG),

$$
r + \eta\frac{\dot{\hat c}}{\hat c} - \frac{\dot{\hat q}}{\hat q} = \rho - n + (\eta - 1)g + (\eta - 1)(\tilde g - g) = a.
$$

So part 1 reads

$$
-\varphi\dot E = a(\phi - \varphi E) - \varepsilon\zeta\gamma T/(\rho - n + \varepsilon).
$$

Dividing by $-\varphi < 0$ gives part 2.

*Part 3.* Each factor of $b$ is positive, because $\varepsilon, \zeta, \gamma, \varphi > 0$, $\rho - n + \varepsilon > 0$ and $\varepsilon + \vartheta > 0$. Substituting (A2) into part 2 gives

$$
\frac{\varepsilon\zeta\gamma T}{(\rho - n + \varepsilon)\varphi} = \frac{\varepsilon^2\zeta^2\gamma}{(\rho - n + \varepsilon)(\varepsilon + \vartheta)\varphi}\, S = bS.
$$

Then $\ddot S = \dot E = a\dot S - a\phi/\varphi + bS = a\dot S + bS - c$.

The hypotheses (A1), (A2) and (BG) are approximations in the source. Nothing here asserts that they hold exactly along an optimal path, or that they are consistent with one another over a whole path.

## Expansion

Statement prerequisites:

- [The cumulative-emissions climate–economy model and its first-order conditions](cumulative-emissions-model-and-hamiltonian-first-order-conditions.md)

Proof prerequisites:

None beyond the page linked under Depends on.

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Section 2 (the balanced-growth assumption and (11)), and Section 3, Assumptions 1 and 2 and equations (16)–(24), printed pp. 114–115.

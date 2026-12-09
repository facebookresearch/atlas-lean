# The cumulative-emissions climate–economy model and its first-order conditions

This page fixes the model of Dietz and Venmans in which warming responds to cumulative CO₂ emissions with a short delay, and records the first-order conditions of its current-value Hamiltonian as identities.

**Model.** The parameters are an adjustment rate $\varepsilon > 0$, a transient climate response to cumulative emissions $\zeta > 0$, a damage coefficient $\gamma > 0$, abatement-cost coefficients $\phi > 0$ and $\varphi > 0$, population growth $n$, labour-augmenting productivity growth $g$, a utility discount rate $\rho$, an elasticity parameter $\eta > 0$ with $\eta \ne 1$, and a depreciation rate $\delta$. Let $f : (0, \infty) \to (0, \infty)$ be differentiable. The state at time $t \ge 0$ is cumulative emissions $S$, warming $T$ and capital per effective worker $\hat k > 0$; the controls are consumption per effective worker $\hat c > 0$ and the emissions flow $E$. Output per effective worker is

$$
\hat q(\hat k, E, T) = f(\hat k)\, \exp\!\Big(-\frac{\gamma}{2}T^2 + \phi E - \frac{\varphi}{2}E^2\Big),
$$

and the state evolves by

$$
\dot S = E, \qquad \dot T = \varepsilon(\zeta S - T), \qquad \dot{\hat k} = \hat q - \hat c - (\delta + n + g)\hat k.
$$

Consumption per capita is $c = \hat c\, e^{gt}$, and welfare is $\int_0^\infty e^{(n - \rho)t}\, c^{1-\eta}/(1 - \eta)\, dt$. Since $c^{1-\eta} = \hat c^{1-\eta} e^{(1-\eta)gt}$, the integrand equals $e^{-rt}\, \hat c^{1-\eta}/(1-\eta)$ with

$$
r = \rho - n + (\eta - 1)g.
$$

**Hamiltonian.** With multipliers $\lambda_S$, $\lambda_T$ and $\lambda_{\hat k}$, written so that $\lambda_S$ and $\lambda_T$ are the prices of a reduction in $S$ and in $T$, the current-value Hamiltonian is

$$
H = \frac{\hat c^{1-\eta}}{1 - \eta} - \lambda_S E - \lambda_T\, \varepsilon(\zeta S - T) + \lambda_{\hat k}\big[\hat q(\hat k, E, T) - \hat c - (\delta + n + g)\hat k\big].
$$

On an interval of times, say that differentiable functions $\hat c$, $E$, $S$, $T$, $\hat k$, $\lambda_S$, $\lambda_T$, $\lambda_{\hat k}$ satisfy the *first-order conditions* if, at every time in the interval,

$$
\frac{\partial H}{\partial \hat c} = 0, \qquad \frac{\partial H}{\partial E} = 0, \qquad \dot\lambda_S = r\lambda_S + \frac{\partial H}{\partial S}, \qquad \dot\lambda_T = r\lambda_T + \frac{\partial H}{\partial T}, \qquad \dot\lambda_{\hat k} = r\lambda_{\hat k} - \frac{\partial H}{\partial \hat k},
$$

the signs of the first two costate equations reflecting that $\lambda_S$ and $\lambda_T$ enter $H$ with a minus sign. The source calls these conditions necessary for a maximum. This page uses them only as hypotheses and makes no claim that a path satisfying them exists, is optimal, or that optimal paths satisfy them.

**Theorem.** On an interval where the first-order conditions hold, with $\hat q$ evaluated along the path:

1. $\lambda_{\hat k} = \hat c^{-\eta}$ and $\lambda_S = \hat c^{-\eta}\, \hat q\, (\phi - \varphi E)$;
2. $\dot\lambda_S = r\lambda_S - \varepsilon\zeta\lambda_T$;
3. $\dot\lambda_T$ $= (r + \varepsilon)\lambda_T - \hat c^{-\eta}\, \hat q\, \gamma T$;

4. $\dfrac{\partial \hat q}{\partial \hat k} - \delta$ $= \eta\Big(\dfrac{\dot{\hat c}}{\hat c} + g\Big) + \rho$.

**Proof.** *Part 1.* $\partial H/\partial \hat c = \hat c^{-\eta} - \lambda_{\hat k}$, so $\lambda_{\hat k} = \hat c^{-\eta}$. By the chain rule $\partial \hat q/\partial E = \hat q\,(\phi - \varphi E)$, so

$$
\partial H/\partial E = -\lambda_S + \lambda_{\hat k}\, \hat q\, (\phi - \varphi E),
$$

and its vanishing gives the formula for $\lambda_S$.

*Part 2.* $\partial H/\partial S = -\varepsilon\zeta\lambda_T$.

*Part 3.* $\partial \hat q/\partial T = -\gamma T \hat q$, so

$$
\partial H/\partial T = \varepsilon\lambda_T - \lambda_{\hat k}\gamma T\hat q = \varepsilon\lambda_T - \hat c^{-\eta}\hat q\gamma T.
$$

*Part 4.*

$$
\partial H/\partial \hat k = \lambda_{\hat k}\big(\partial\hat q/\partial\hat k - (\delta + n + g)\big).
$$

Since $\lambda_{\hat k} = \hat c^{-\eta}$ with $\hat c > 0$ differentiable,

$$
\dot\lambda_{\hat k} = -\eta\, \hat c^{-\eta - 1}\dot{\hat c} = -\eta (\dot{\hat c}/\hat c)\lambda_{\hat k}.
$$

Dividing the costate equation for $\lambda_{\hat k}$ by $\lambda_{\hat k} > 0$ gives

$$
-\eta\frac{\dot{\hat c}}{\hat c} = r - \frac{\partial \hat q}{\partial \hat k} + \delta + n + g,
$$

and substituting $r = \rho - n + (\eta - 1)g$ gives

$$
\partial\hat q/\partial\hat k - \delta = \eta\,\dot{\hat c}/\hat c + \rho + \eta g.
$$

Part 1 is the source's statement that the social cost of carbon equals the marginal abatement cost, and part 4 is the Ramsey rule.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Section 2 (equations (2)–(10)), and Section 3, the current-value Hamiltonian and the necessary conditions (12)–(15), printed pp. 112–115.

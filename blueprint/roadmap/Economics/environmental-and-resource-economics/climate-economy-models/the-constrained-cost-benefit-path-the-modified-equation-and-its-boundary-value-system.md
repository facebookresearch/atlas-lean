# The constrained cost-benefit path: the modified equation and its boundary-value system

Work in [the constrained problem](under-a-binding-cumulative-emissions-constraint-the-carbon-price-adds-a-hotelling-premium.md) of the model without the warming delay: the constraint $S \le \bar S$ is adjoined with a multiplier $\theta \ge 0$, and the first-order conditions include

$$
\hat c^{-\eta}\hat q\,(\phi - \varphi E) = \lambda_S + \theta, \qquad \dot\lambda_S = r\lambda_S - \hat c^{-\eta}\hat q\,\gamma\zeta^2 S,
$$

with $r = \rho - n + (\eta - 1)g$, under the balanced-growth hypothesis (BG) $\dot{\hat c}/\hat c = \dot{\hat q}/\hat q = \tilde g - g$. As on [the model without delay](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md), put $a = \rho - n + (\eta - 1)\tilde g$, $b_0 = \gamma\zeta^2/\varphi$ and $c = a\phi/\varphi$. As in [solutions of the cumulative-emissions equation](solutions-of-the-cumulative-emissions-equation-and-the-stable-transition.md), let $r_1 < 0 < r_2$ be the roots of $x^2 - ax - b_0$.

**Theorem.**

1. If $\theta$, $E$ and $\dot S = E$ are differentiable on an interval where the two displayed conditions and (BG) hold, then there, with $w = \hat c^{-\eta}\hat q > 0$,

    $$
    \ddot S = a\dot S + b_0 S - c + \frac{r\theta - \dot\theta}{\varphi w}.
    $$

2. On an interval where $\theta = 0$, this is $\ddot S = a\dot S + b_0 S - c$.
3. Let $\bar t > 0$, and let $S$ be twice differentiable on $\mathbb{R}$ with $\ddot S = a\dot S + b_0 S - c$ on $(0, \bar t)$, $S(0) = S_0$, $S(\bar t) = \bar S$ and $\dot S(\bar t) = 0$. Then there are unique $k_1, k_2$ with $S(t) = k_1 e^{r_1 t} + k_2 e^{r_2 t} + c/b_0$ on $[0, \bar t]$, and $(k_1, k_2, \bar t)$ satisfies

    $$
    k_1 + k_2 = S_0 - \frac{c}{b_0}, \qquad k_1 e^{r_1\bar t} + k_2 e^{r_2\bar t} = \bar S - \frac{c}{b_0}, \qquad r_1 k_1 e^{r_1\bar t} + r_2 k_2 e^{r_2\bar t} = 0.
    $$

4. For each $\bar t > 0$, the first two equations have exactly one solution $(k_1, k_2)$:

    $$
    k_1 = \frac{(S_0 - c/b_0)e^{r_2\bar t} - (\bar S - c/b_0)}{e^{r_2\bar t} - e^{r_1\bar t}}, \qquad k_2 = \frac{(\bar S - c/b_0) - (S_0 - c/b_0)e^{r_1\bar t}}{e^{r_2\bar t} - e^{r_1\bar t}},
    $$

    and $\bar t$ is a root of the third equation with these $k_1, k_2$.

**Proof.** *Part 1.* Put $m = \phi - \varphi E$, so $wm = \lambda_S + \theta$. Differentiating and using the second condition,

$$
\dot w\, m + w\,\dot m = \dot\lambda_S + \dot\theta = r(wm - \theta) - w\gamma\zeta^2 S + \dot\theta.
$$

Under (BG), $\dot w/w = -(\eta - 1)(\tilde g - g)$, so $r - \dot w/w = a$. Dividing by $w$ gives $\dot m = am - \gamma\zeta^2 S + (\dot\theta - r\theta)/w$. Since $\ddot S = \dot E = -\dot m/\varphi$ and $am = -a\varphi(E - \phi/\varphi)$, this gives the formula.

*Part 2.* Put $\theta = \dot\theta = 0$.

*Part 3.* The argument of part 2 of [solutions of the cumulative-emissions equation](solutions-of-the-cumulative-emissions-equation-and-the-stable-transition.md) uses the equation only on the open interval where it holds, together with the [mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md) on closed subintervals. Run on $(0, \bar t)$, it gives the representation on $[0, \bar t]$. For uniqueness, if $d_1 e^{r_1 t} + d_2 e^{r_2 t} = 0$ on $[0, \bar t]$, then evaluating at $0$ and at $\bar t$ gives $d_1 + d_2 = 0$ and $d_1(e^{r_1\bar t} - e^{r_2\bar t}) = 0$, so $d_1 = d_2 = 0$. The three equations are $S(0) = S_0$, $S(\bar t) = \bar S$ and $\dot S(\bar t) = 0$ in this form.

*Part 4.* The determinant of the first two equations in $(k_1, k_2)$ is $e^{r_2\bar t} - e^{r_1\bar t} > 0$ for $\bar t > 0$, and Cramer's rule gives the formulas.

This is the exact content of the source's Appendix E: the modified equation (45), and the three boundary conditions for $(k_1, k_2, \bar t)$ in the regime where the constraint is slack on $[0, \bar t)$ and binds from $\bar t$ on. Three points are not claimed here and are held:

- the source's step that $E(\bar t) = 0$ because the multiplier is continuous (a junction condition for state constraints), which part 3 takes as a hypothesis;
- the existence or uniqueness of a root $\bar t$ of the third equation;
- the source's approximate closed forms (46)–(47), which treat one exponential as negligible.

## Depends on

- [Under a binding cumulative-emissions constraint the carbon price adds a Hotelling premium](under-a-binding-cumulative-emissions-constraint-the-carbon-price-adds-a-hotelling-premium.md)
- [Solutions of the cumulative-emissions equation and the stable transition](solutions-of-the-cumulative-emissions-equation-and-the-stable-transition.md)

## Proof depends on

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Appendix E, conditions (38)–(44), the modified equation (45), the regime definition and the three boundary conditions, printed pp. 126–127.

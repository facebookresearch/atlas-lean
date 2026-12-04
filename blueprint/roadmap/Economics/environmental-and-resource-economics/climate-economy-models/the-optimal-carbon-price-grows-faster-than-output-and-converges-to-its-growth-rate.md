# The optimal carbon price grows faster than output and converges to its growth rate

Work in the [model without the warming delay](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md), on $[0, \infty)$, with its first-order conditions and the balanced-growth hypothesis (BG) $\dot{\hat c}/\hat c = \dot{\hat q}/\hat q = \tilde g - g$, and with $a$, $b_0 = \gamma\zeta^2/\varphi$ and $c = a\phi/\varphi$ as there. Aggregate output is $Q = \hat L\hat q$ with effective labour $\hat L = e^{(n+g)t}$. The carbon price is the marginal product of emissions in aggregate output,

$$
p = \frac{\partial Q}{\partial E} = Q\,(\phi - \varphi E),
$$

which in the source's decentralization is the Pigouvian tax. Abatement is $A = \phi/\varphi - E$, so $\phi - \varphi E = \varphi A$.

**Theorem.**

1. $Q(t) = Q(0)e^{(\tilde g + n)t}$, so $p(t) = Q(0)e^{(\tilde g + n)t}(\phi - \varphi E(t))$.
2. At times where $A > 0$, $\dot p/p = \tilde g + n + \dot A/A$. At times where $\phi - \varphi E \ne 0$, also

    $$
    \frac{\dot p}{p} = \rho + \eta\tilde g - \frac{\gamma\zeta^2 S}{\phi - \varphi E}.
    $$

3. Suppose that $a > 0$ and that $S$ is twice differentiable on $\mathbb{R}$, satisfies the equation of the model page on $(0, \infty)$ and is bounded on $[0, \infty)$. Then for every $t \ge 0$,

    $$
    \phi - \varphi E(t) = \lim_{R \to \infty} \int_t^R e^{-a(\tau - t)}\,\gamma\zeta^2 S(\tau)\, d\tau,
    $$

    so the marginal abatement cost as a share of output equals the discounted stream of marginal damages as a share of output.

4. Under the hypotheses of part 3, suppose also $S(0) < c/b_0$ and $E(0) < \phi/\varphi$. Then for every $t \ge 0$, $A(t) > 0$ and $\dot p(t)/p(t) > \tilde g + n$. As $t \to \infty$, $\dot p/p \to \tilde g + n$ and $p/Q \to \phi$.

**Proof.** *Part 1.* Under (BG), $\hat q(t) = \hat q(0)e^{(\tilde g - g)t}$, because $\log\hat q$ has constant derivative $\tilde g - g$ (by the [mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md), applied to $\log\hat q(t) - (\tilde g - g)t$ on each $[s, t] \subset [0, \infty)$, where its derivative vanishes). Multiplying by $\hat L = e^{(n+g)t}$ gives $Q$. Since $\hat L$ does not depend on $E$,

$$
\partial Q/\partial E = \hat L\,\partial\hat q/\partial E = Q(\phi - \varphi E).
$$

*Part 2.* From part 1, $\log p = \log Q(0) + (\tilde g + n)t + \log(\varphi A)$, so $\dot p/p = \tilde g + n + \dot A/A$. For the second formula, note that $p = \hat L\hat q(\phi - \varphi E) = \hat L\hat c^{\eta}\lambda_S$ by the first-order conditions. So

$$
\frac{\dot p}{p} = n + g + \eta\frac{\dot{\hat c}}{\hat c} + \frac{\dot\lambda_S}{\lambda_S} = n + g + \eta(\tilde g - g) + r - \frac{\gamma\zeta^2 S}{\phi - \varphi E},
$$

using $\dot\lambda_S = r\lambda_S - \hat c^{-\eta}\hat q\gamma\zeta^2 S$ and $\lambda_S = \hat c^{-\eta}\hat q(\phi - \varphi E)$. With $r = \rho - n + (\eta - 1)g$, the constant terms add up to $\rho + \eta\tilde g$.

*Part 3.* Put $m = \phi - \varphi E$. The equation $\dot E = a(E - \phi/\varphi) + b_0 S$ of the model page gives $\dot m = -\varphi\dot E = am - \gamma\zeta^2 S$. Fix $t \ge 0$. The function $\tau \mapsto e^{-a(\tau - t)}m(\tau)$ is continuous on $[t, R]$ and differentiable with derivative $-e^{-a(\tau - t)}\gamma\zeta^2 S(\tau)$, which is continuous. By the [integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md),

$$
e^{-a(R - t)}m(R) - m(t) = -\int_t^R e^{-a(\tau - t)}\gamma\zeta^2 S(\tau)\, d\tau.
$$

By [solutions of the cumulative-emissions equation](solutions-of-the-cumulative-emissions-equation-and-the-stable-transition.md) (part 3, with $b = b_0$), $\dot S = E$ is bounded on $[0, \infty)$, so $m$ is bounded there. Since $a > 0$, $e^{-a(R - t)}m(R) \to 0$ as $R \to \infty$, which gives the limit.

*Part 4.* By the same page (parts 3 and 4), $S$ is bounded only if $k_2 = 0$. Then $E(t) = r_1(S(0) - c/b_0)e^{r_1 t}$ with $r_1 < 0$, so $E > 0$, $E$ is strictly decreasing, $\dot E = r_1 E$ and $E \to 0$. Hence $A(t) = \phi/\varphi - E(t) \ge \phi/\varphi - E(0) > 0$, and $\dot A = -\dot E = -r_1 E > 0$. Part 2 then gives $\dot p/p > \tilde g + n$. As $t \to \infty$, $\dot A = -r_1 E \to 0$ and $A \to \phi/\varphi > 0$, so $\dot p/p \to \tilde g + n$. Finally $p/Q = \phi - \varphi E \to \phi$.

Part 1 is the source's Proposition 2, and parts 2 and 4 are its discussion of the growth of the price, with the hypothesis $E(0) < \phi/\varphi$ (a positive initial price) made explicit. With $T = \zeta S$, the last term of the second formula in part 2 is $\gamma\zeta T/(\phi - \varphi E)$. This differs by the factor $\zeta$ in the last term from the formula printed in the source,

$$
\frac{\dot p^\ast}{p^\ast} = \rho + \eta\tilde g - \frac{\gamma T}{\phi - \varphi E};
$$

the version here is the one the first-order conditions above give. Part 3 is the source's equation (25) in the model without delay, with discount rate $a = \rho - n + (\eta - 1)\tilde g$.

## Depends on

- [Peak warming when warming responds instantly to cumulative emissions](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md)
- [Solutions of the cumulative-emissions equation and the stable transition](solutions-of-the-cumulative-emissions-equation-and-the-stable-transition.md)

## Proof depends on

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: equation (25), printed p. 116; Section 3.3, Proposition 2 (equation (32)) and the growth of the optimal price, printed p. 120; Appendix A, printed pp. 124–125.

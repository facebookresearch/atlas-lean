# Under a binding cumulative-emissions constraint the carbon price adds a Hotelling premium

Work in the [model without the warming delay](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md) with the balanced-growth hypothesis (BG), $a = \rho - n + (\eta - 1)\tilde g > 0$, aggregate output $Q$ and carbon price $p = Q(\phi - \varphi E)$ as on [the optimal carbon price](the-optimal-carbon-price-grows-faster-than-output-and-converges-to-its-growth-rate.md). Add the constraint $S \le \bar S$ on cumulative emissions. The source adjoins it with a multiplier $\theta \ge 0$, and its first-order conditions include

$$
\hat c^{-\eta}\hat q\,(\phi - \varphi E) = \lambda_S + \theta, \qquad \dot\lambda_S = r\lambda_S - \hat c^{-\eta}\hat q\,\gamma\zeta^2 S,
$$

together with complementary slackness. As before, these conditions are hypotheses here. Write $m = \phi - \varphi E$ for the marginal abatement cost as a share of output, and let $\bar t > 0$ be the time the constraint starts to bind.

**Theorem.** Suppose $E$ and $S$ are differentiable on $\mathbb{R}$ with $\dot S = E$, and that the following hold:

- (C1) on $[0, \bar t)$, $\theta = 0$, and the two displayed conditions and (BG) hold;
- (C2) $E(\bar t) = 0$, and $S(\tau) = \bar S$ for all $\tau \ge \bar t$.

Then:

1. on $(0, \bar t)$, $\dot m = am - \gamma\zeta^2 S$;
2. for every $t \in [0, \bar t]$, with

    $$
    \mathrm{SCC}_\%(t) = \lim_{R\to\infty}\int_t^R e^{-a(\tau - t)}\gamma\zeta^2 S(\tau)\, d\tau
    $$

    (the limit exists),

    $$
    m(t) = \mathrm{SCC}_\%(t) + P\, e^{-a(\bar t - t)}, \qquad P = \phi - \frac{\gamma\zeta^2\bar S}{a};
    $$

3. in levels, for $t \in [0, \bar t]$,

    $$
    p(t) = Q(t)\,\mathrm{SCC}_\%(t) + P\, Q(\bar t)\, e^{-(\rho + \eta\tilde g)(\bar t - t)};
    $$

4. $P > 0$ if and only if $\bar S < a\phi/(\gamma\zeta^2)$. When $\tilde g = g$, this holds exactly when $\bar S$ is below the stationary cumulative emissions $S_0^\ast$ of the unconstrained model.

**Proof.** *Part 1.* On $[0, \bar t)$ the first displayed condition reads $\lambda_S = \hat c^{-\eta}\hat q\, m$, and the computation of part 2 on the model page gives $-\varphi\dot E = am - \gamma\zeta^2 S$ under (BG). So $\dot m = -\varphi\dot E = am - \gamma\zeta^2 S$.

*Part 2.* Fix $t < \bar t$. The function $\tau \mapsto e^{-a(\tau - t)}m(\tau)$ is continuous on $[t, \bar t]$, with derivative $-e^{-a(\tau - t)}\gamma\zeta^2 S(\tau)$ on $(t, \bar t)$, which is continuous. By the [integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), and using $m(\bar t) = \phi$ from (C2),

$$
m(t) = \int_t^{\bar t} e^{-a(\tau - t)}\gamma\zeta^2 S(\tau)\, d\tau + \phi\, e^{-a(\bar t - t)}.
$$

For $R \ge \bar t$, (C2) gives

$$
\int_{\bar t}^R e^{-a(\tau - t)}\gamma\zeta^2\bar S\, d\tau = e^{-a(\bar t - t)}\gamma\zeta^2\bar S\,(1 - e^{-a(R - \bar t)})/a,
$$

which tends to $e^{-a(\bar t - t)}\gamma\zeta^2\bar S/a$. So the limit defining $\mathrm{SCC}_\%(t)$ exists and equals

$$
\int_t^{\bar t} e^{-a(\tau - t)}\gamma\zeta^2 S\, d\tau + e^{-a(\bar t - t)}\gamma\zeta^2\bar S/a,
$$

which gives the formula. At $t = \bar t$ the formula reads $\phi = \gamma\zeta^2\bar S/a + P$.

*Part 3.* By part 1 of the carbon-price page, $Q(t) = Q(\bar t)e^{-(\tilde g + n)(\bar t - t)}$. Also $a + \tilde g + n = \rho + \eta\tilde g$. Multiply part 2 by $Q(t)$.

*Part 4.* Since $a, \gamma, \zeta > 0$, $P > 0$ exactly when $\bar S < a\phi/(\gamma\zeta^2)$. With $\tilde g = g$ the right side is $c/b_0 = S_0^\ast$.

This is the source's Proposition 3 and Appendix E. The premium share $P e^{-a(\bar t - t)}$ grows at the rate $a$, and in levels the premium grows at $\rho + \eta\tilde g$. The theorem uses $\tilde g$ in the coefficient of $\bar S$; with $\tilde g = g$ it is the coefficient of the source's (33). Measured against output per capita, which grows at $\tilde g$, the premium grows at $\rho - n + \eta\tilde g$. The source's (33) prints the discount factor of the premium as $e^{-(\rho - n + \eta\tilde g)(\bar t - t)}$, with aggregate output $Q_{\bar t}$; part 3 here has $e^{-(\rho + \eta\tilde g)(\bar t - t)}$, which is what follows when aggregate output grows at $\tilde g + n$, as in the source's Proposition 2. The source's further remark, that emissions are lower everywhere on the constrained path than on the unconstrained one, is not claimed here.

## Depends on

- [Peak warming when warming responds instantly to cumulative emissions](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md)
- [The optimal carbon price grows faster than output and converges to its growth rate](the-optimal-carbon-price-grows-faster-than-output-and-converges-to-its-growth-rate.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Section 4.1, Proposition 3 (equation (33), printed pp. 121–122; Appendix E (equations (38)–(45) and the derivation of Proposition 3), printed pp. 126–127.

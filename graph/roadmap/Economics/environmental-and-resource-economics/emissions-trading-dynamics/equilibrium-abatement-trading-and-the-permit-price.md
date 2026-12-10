# Equilibrium abatement, trading and the permit price

In the setting of [the closed-form value function for abatement and permit trading](closed-form-value-function-for-permit-abatement-and-trading.md), firms $j \in I$ are distributed by a probability measure $m$, with $r > 0$, $\varrho, \nu > 0$, a marginal-cost intercept $\Pi_t = \Pi_0 e^{rt}$, and $g(t) = e^{rT} - e^{rt}$, so that $h_t = r e^{rt}/g(t)$ for $t < T$. Write $R^I_t = \int_I R^j_t\, dm(j)$ for the aggregate expected required abatement.

**Theorem.** Fix $t < T$.

1. *(Strategies from the value function.)* Inserting $D_R w$ for the function $w$ of the closed-form page into the minimizers of [the HJB equation after optimization](the-permit-trading-hjb-equation-after-optimizing-abatement-and-trading.md) gives

    $$
    \alpha^j_t = \frac{P_t - \Pi_t}{2(\nu + \varrho)} + \frac{\nu}{\nu + \varrho}h_t R^j_t, \qquad \beta^j_t = \frac{P_t - \Pi_t}{2(\nu + \varrho)} - \frac{\varrho}{\nu + \varrho}h_t R^j_t.
    $$

2. *(Market clearing.)* If every firm uses these strategies and $\int_I\beta^j_t\, dm(j) = 0$, then $P_t = \Pi_t + 2\varrho h_t R^I_t$, aggregate abatement is $\alpha_t = \int_I\alpha^j_t\, dm(j) = h_t R^I_t$, and $\beta^j_t - \alpha^j_t = -h_t R^j_t$.
3. *(Price and abatement paths.)* If $R^I_t = g(t)\big(R^I_0/g(0) + N_t\big)$ for some real $N_t$, then

    $$
    \alpha_t = r e^{rt}\Big(\frac{R^I_0}{e^{rT} - 1} + N_t\Big), \qquad P_t = \Pi_t + 2\varrho\, r e^{rt}\Big(\frac{R^I_0}{e^{rT} - 1} + N_t\Big).
    $$

    In particular, with no revisions of expected required abatement ($N \equiv 0$), the deterministic path $R^I_t = R^I_0\, g(t)/g(0)$ solves $\dot R^I = -h R^I$. Then aggregate abatement and the permit price grow at the rate $r$, so the present-value price $e^{-rt}P_t$ is constant.

**Proof.** *Part 1.* From the closed-form page,

$$
D_R w = \dfrac{2r\nu\varrho R}{g(t)(\nu + \varrho)} + e^{-rt}\Big(\pi + \dfrac{\varrho(p - \pi)}{\nu + \varrho}\Big),
$$

so

$$
e^{rt}D_R w - \pi = \dfrac{2\nu\varrho h_t R}{\nu + \varrho} + \dfrac{\varrho(p - \pi)}{\nu + \varrho}
$$

and

$$
p - e^{rt}D_R w = \dfrac{\nu(p - \pi)}{\nu + \varrho} - \dfrac{2\nu\varrho h_t R}{\nu + \varrho}.
$$

Dividing by $2\varrho$ and $2\nu$ gives $\alpha$ and $\beta$, at $p = P_t$, $\pi = \Pi_t$, $R = R^j_t$.

*Part 2.* Integrating $\beta^j_t$ against the probability measure $m$ gives

$$
(P_t - \Pi_t)/(2(\nu + \varrho)) - \varrho h_t R^I_t/(\nu + \varrho) = 0,
$$

so $P_t - \Pi_t = 2\varrho h_t R^I_t$. Then

$$
\alpha_t = \varrho h_t R^I_t/(\nu + \varrho) + \nu h_t R^I_t/(\nu + \varrho) = h_t R^I_t,
$$

and the difference $\beta^j - \alpha^j$ follows from part 1.

*Part 3.* $h_t g(t) = r e^{rt}$ and $g(0) = e^{rT} - 1$, so $h_t R^I_t = r e^{rt}(R^I_0/g(0) + N_t)$, and part 2 gives both formulas. For $N \equiv 0$, $\dot g = -r e^{rt} = -h g$ gives $\dot R^I = -h R^I$. Then $e^{-rt}P_t = \Pi_0 + 2\varrho r R^I_0/(e^{rT} - 1)$ is constant.

This is the source's equilibrium of its Section 2.2 and Appendix A: the strategies, the clearing price (7), and aggregate abatement (2). The source writes the solution of $dR^I_t = -h_t R^I_t\, dt + d\mathbb E_t[Y(0, T)]$ as $N_t = \int_0^t d\mathbb E_s[Y(0, T)]/g(s)$. Part 3 holds for any $N_t$, and that stochastic solution formula is not derived here. With $N \equiv 0$, which is the fully floating cap, the price is constant in present value.

## Depends on

- [Closed-form value function for abatement and permit trading](closed-form-value-function-for-permit-abatement-and-trading.md)
- [The permit-trading HJB equation after optimizing abatement and trading](the-permit-trading-hjb-equation-after-optimizing-abatement-and-trading.md)

## Proof depends on

None beyond the pages linked under Depends on.

## Sources

- S. Kollenberg and L. Taschini, "Emissions trading systems with cap adjustments", *Journal of Environmental Economics and Management* 80:20–36, 2016, <https://doi.org/10.1016/j.jeem.2016.09.003>; accepted manuscript (LSE Research Online): Section 2.2 (equilibrium strategies, price and aggregate abatement (2)), PDF pp. 8–10 of the accepted manuscript; Appendix A (market clearing (7), the dynamics of $R$ and $P$, and the strategies from the value function), PDF pp. 19–22.

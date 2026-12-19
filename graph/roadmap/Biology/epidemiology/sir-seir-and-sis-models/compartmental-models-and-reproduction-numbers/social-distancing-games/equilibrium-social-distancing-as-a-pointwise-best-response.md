# Equilibrium social distancing as a pointwise best response

**Setting.** Let the [parameters](../../../../not-yet-classified/social-distancing-game/distancing-game-params.md) be: $b \ge 0$ the baseline transmission rate, $g$ the removal rate, $N > 0$ the population size, $c_I$ the cost of a day of illness and $V_R$ the value of the removed state. The [relative risk](../../../../not-yet-classified/social-distancing-game/is-relative-risk.md) $\beta$ of a daily investment $\kappa$ in distancing satisfies, on $[0, \infty)$, $\beta(0) = 1$ and $\beta \ge 0$, and is antitone and, by diminishing returns, convex. Let the prevalence $I(t)$ be [an epidemic course](../../../../not-yet-classified/social-distancing-game/is-prevalence-course.md): nonnegative on $[0, \infty)$ and integrable on every interval $(0, T]$.

One susceptible individual using the investment $\kappa(t)$ is infected at [hazard](../../../../not-yet-classified/social-distancing-game/infection-hazard.md) $b\, \beta(\kappa(t))\, I(t)/N$. Distancing costs $\kappa$ per day, and the [value of the infected state](../../../../not-yet-classified/social-distancing-game/infected-value.md) is $V_I = V_R - c_I/g$ (with $c_I/0$ read as $0$). The [value of the susceptible state](../../../../not-yet-classified/social-distancing-game/susceptible-value.md) at time $t$ is

$$V_S(t) = \int_t^\infty \exp\Big(-\int_t^s b\, \beta(\kappa(r))\, \frac{I(r)}{N}\, dr\Big) \Big(-\kappa(s) + b\, \beta(\kappa(s))\, \frac{I(s)}{N}\, V_I\Big)\, ds.$$

An investment is [*admissible*](../../../../not-yet-classified/social-distancing-game/is-admissible-investment.md) if it is almost everywhere measurable on $(0, \infty)$, nonnegative on $[0, \infty)$, and its expected cost is finite: $t \mapsto E(t)\, \kappa(t)$ is integrable on $(0, \infty)$, where $E(t) = \exp(-\int_0^t b\, \beta(\kappa(s))\, I(s)/N\, ds)$ is the [probability of escaping infection](../../../../not-yet-classified/social-distancing-game/escape-prob.md) up to time $t$. A [*best response*](../../../../not-yet-classified/social-distancing-game/is-best-investment.md) to $I$ is an admissible investment whose value $V_S(0)$ is at least that of every admissible investment.

**Proposition (pointwise best response, necessary condition).** If $\kappa$ is a best response to $I$, then at almost every time $t > 0$, $\kappa(t)$ minimizes the [instantaneous expected loss](../../../../not-yet-classified/social-distancing-game/distancing-loss.md)

$$k + \beta(k)\, \Delta(t), \qquad \Delta(t) = b\, \frac{I(t)}{N}\, \big(V_S(t) - V_I\big),$$

over $k \ge 0$, where $\Delta(t)$ is the [value at stake](../../../../not-yet-classified/social-distancing-game/value-at-stake.md) (the maximum principle, Eq. (13) of the source).

## Related topics

- [The adjoint equation of the susceptible state](../../../../not-yet-classified/social-distancing-game/ae-has-deriv-at-susceptible-value.md): for an admissible investment, at almost every $t > 0$, $-V_S'(t) = -\kappa(t) + b\, \beta(\kappa(t))\, (I(t)/N)\, (V_I - V_S(t))$.
- [The adjoint equation of the infected state](../../../../not-yet-classified/social-distancing-game/has-deriv-at-infected-value.md): for $g \ne 0$, the constant value $V_I = V_R - c_I/g$ satisfies $-V_I' = -c_I + g(V_R - V_I)$.
- [The minimizers of the expected loss](../../../../not-yet-classified/social-distancing-game/is-min-on-distancing-loss-iff.md): if $\beta$ is differentiable on $[0, \infty)$, then $k \ge 0$ minimizes $k + \beta(k)\Delta$ exactly when $k = 0$ and $-\beta'(0)\Delta \le 1$, or $k > 0$ and $-\beta'(k)\Delta = 1$.
- [The best investment is unique](../../../../not-yet-classified/social-distancing-game/exists-unique-is-min-on-distancing-loss.md): if $\beta$ is moreover strictly convex, exactly one $k \ge 0$ minimizes $k + \beta(k)\Delta$.
- [Zero investment at small prevalence or small value at stake](../../../../not-yet-classified/social-distancing-game/eq-zero-of-is-min-on-distancing-loss-of.md) and [the best investment increases with prevalence and with the value at stake](../../../../not-yet-classified/social-distancing-game/le-of-is-min-on-distancing-loss-of-le.md): for a strictly convex differentiable $\beta$, the minimizer is $0$ when $-\beta'(0)\, b\, i\, v \le 1$, and, for $b \ge 0$, it does not decrease when the prevalence $i \ge 0$ and the value at stake $v \ge 0$ increase.
- [Nash equilibrium of the social distancing game](../../../../not-yet-classified/social-distancing-game/is-distancing-nash.md): a feedback strategy $\kappa^\star(S, I)$ is a Nash equilibrium along $(S, I, R)$ when $(S, I, R)$ solves the SIR system with transmission scaled by $\beta(\kappa^\star(S, I))$ and $t \mapsto \kappa^\star(S(t), I(t))$ is a best response to $I$; by [the maximum principle for Nash equilibria](../../../../not-yet-classified/social-distancing-game/ae-is-min-on-distancing-loss-2.md), if its prevalence $I$ is nonnegative on $[0, \infty)$ and integrable on every interval $(0, T]$, it then minimizes the instantaneous expected loss at almost every time $t > 0$.

## Sources

- T. C. Reluga, "Game theory of social distancing in response to an epidemic", PLoS Computational Biology 6 (2010), e1000793, sections "The Social Distancing Game" and "Game Analysis", <https://doi.org/10.1371/journal.pcbi.1000793> (PMC2877723). The source states the maximum principle (13) for a subgame perfect equilibrium $c^*$, with the population strategy $\bar c = c^*$; the statement above is for a best response to any given epidemic course.

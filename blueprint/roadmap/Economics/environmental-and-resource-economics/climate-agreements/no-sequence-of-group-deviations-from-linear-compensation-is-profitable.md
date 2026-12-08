# No sequence of group deviations from linear compensation is profitable

Consider the repeated public good game of the [linear compensation strategy](linear-compensation-strategy.md), with target $Q^\star$, cost sensitivity $\gamma^\star = \gamma(Q^\star)$, group target marginal benefits $\beta_G = \sum_{i \in G} f_i'(Q^\star)$, and a compensation factor $\alpha$ satisfying the bound of [linear compensation deters one-period group deviations](linear-compensation-deters-one-period-group-deviations.md). Fix a period $t_0$ and any history before it. All players except those in a group $G$ of fewer than $n$ players apply linear compensation from $t_0$ on. The players value payoffs with weights $w_{t_0, r}$ satisfying $w_{t_0, 0} = 1$, $w_{t_0, r} > 0$ and $\sum_r w_{t_0, r} < \infty$, with $w_{t_0, r+1} > \delta\, w_{t_0, r}$ for every $r$. The last condition holds for exponential discounting with factor above $\delta$. Assume also, on this page, the group form of cost sensitivity at the target: for every group $G$ and all contributions whose liabilities sum to $Q^\star$, if $G$ lowers its joint contribution by $x > 0$, its joint cost falls by at most $\gamma^\star x$, and if $x$ is shifted from the other players to $G$ with the total fixed, its joint cost rises by at least $\gamma^\star x$.

**Theorem.** Whatever strategy $G$ follows from $t_0$ on, its joint discounted payoff from $t_0$ is no larger than if it applied linear compensation from $t_0$ on. Hence, when all players apply linear compensation, no group gains by any deviation in any subgame: the profile is a strong Nash equilibrium in every subgame.

A proof is not yet written on this page. The outline below lists its steps.

*Sketch.* For a deviation lasting finitely many periods, induct on its length. At the last deviation period the history is the same as for the deviation one period shorter. From there, the one-period result together with the weight-ratio condition shows that the last period of shortfall does not pay, valued at $t_0$. For an infinite deviation with shortfalls $x_t > 0$, split into two cases on the discounted total shortfall $\sum_t w_{t_0, t - t_0}x_t$.

- If it is finite, the cost saving after a late return to compliance is at most $\gamma^\star\sum_{t > t_1} w_{t_0, t - t_0}x_t \to 0$. So a profitable infinite deviation would make a finite truncation profitable, which the finite case rules out.
- If it is infinite, then $G$'s joint liability stays at least $Q^\star_G$, its joint costs are bounded below, and its joint benefits are at most $f_G(Q^\star) - \beta_Gx_t$. So its payoff is at most

    $$
    W_{t_0}\big(f_G(Q^\star) - C^{\min}_G\big) - \beta_G\sum_t w_{t_0, t - t_0}x_t = -\infty,
    $$

    as in the source's bound [7].

This is the source's footnote 7 (finite sequences) and its Appendix (infinite sequences). The weight-ratio condition is added on this page for the finite induction, and the group form of cost sensitivity is assumed on this page; the source states cost sensitivity for a single player, as properties (i) and (ii) of its framework. The source's discounting conditions [6] state $w_{t, 1} > \delta$ for each period $t$.

## Depends on

- [Linear compensation strategy in repeated public good games](linear-compensation-strategy.md)
- [Linear compensation deters one-period group deviations](linear-compensation-deters-one-period-group-deviations.md)

## Proof outline

Proof steps:

- *Proof step.* Apply the assumed group form of cost sensitivity at liabilities that sum to $Q^\star$ but differ from the targets, including when some members contribute above their liabilities while others fall short.
- *Proof step.* The quantitative one-period comparison: a period of joint shortfall $x$ gains at most $x(\gamma^\star - \beta_G)$, costs at least $x(\gamma^\star - \beta_G)/\delta$ in the next period, and leaves all later liabilities unchanged.
- *Proof step.* The finite-deviation induction under the weight-ratio condition.
- *Proof step.* The two-case infinite-deviation argument with the lower bound on joint costs $C^{\min}_G$.

## Sources

- J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games", *Proceedings of the National Academy of Sciences* 108(38):15739–15744, 2011, <https://doi.org/10.1073/pnas.1106265108>; authors' final draft as accepted for publication in PNAS on 25 July 2011, hosted by the authors' institute (article page = PDF page − 1): Results, "The strategy of Linear Compensation (LinC)", pp. 4–5, with footnote 7, p. 5; Appendix, "Why infinite sequences of deviations do not pay", conditions [6] and bound [7], p. 6.

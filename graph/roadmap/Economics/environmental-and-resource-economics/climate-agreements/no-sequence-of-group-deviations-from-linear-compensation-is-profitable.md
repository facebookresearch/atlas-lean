# No sequence of group deviations from linear compensation is profitable

This node records a goal: a claim of Heitzig, Lessmann and Zou about sequences of deviations, which waits for a proof in a corrected model of their game. The [public good game with a cost sensitivity at the target](public-good-game-with-a-cost-sensitivity-at-the-target.md) is a candidate for this model. For it only the [result for one period](linear-compensation-deters-one-period-group-deviations.md) is derived. That result gives neither the comparison for infinitely many deviations nor the convergence of the discounted payoffs after an arbitrary history. The goal is not stated for the [Repeated public good game of Heitzig, Lessmann and Zou](repeated-public-good-game.md) as that page defines it, whose cost conditions force $\gamma^\star = 0$ for a nonempty game (open issue #27764).

In a nondegenerate model of the source's game with target $Q^\star$, write $\gamma^\star = \gamma(Q^\star)$ and $\beta_G = \sum_{i \in G} f_i'(Q^\star)$. Let the compensation factor $\alpha$ satisfy the bound in [Linear compensation deters one-period group deviations](linear-compensation-deters-one-period-group-deviations.md). Fix a period $t_0$ and any history before it. All players except those in a group $G$ of fewer than $n$ players apply linear compensation from $t_0$ on. The players value payoffs with weights $w_{t_0, r}$ satisfying $w_{t_0, 0} = 1$, $w_{t_0, r} > 0$ and $\sum_r w_{t_0, r} < \infty$, with $w_{t_0, r+1} > \delta\, w_{t_0, r}$ for every $r$. The last condition holds for exponential discounting with factor above $\delta$. Assume also, on this page, the group form of cost sensitivity at the target: for every group $G$ and all contributions whose liabilities sum to $Q^\star$, if $G$ lowers its joint contribution by $x > 0$, its joint cost falls by at most $\gamma^\star x$, and if $x$ is shifted from the other players to $G$ with the total fixed, its joint cost rises by at least $\gamma^\star x$.

**Goal.** The source claims that whatever strategy $G$ follows from $t_0$ on, its joint discounted payoff from $t_0$ is no larger than if it applied linear compensation from $t_0$ on. Hence, when all players apply linear compensation, no group of fewer than $n$ players gains by any deviation in any subgame.

The source argues the goal in its footnote 7 (finite sequences) and its Appendix (infinite sequences). The weight-ratio condition is added on this page for the finite induction, and the group form of cost sensitivity is assumed on this page; the source states cost sensitivity for a single player, as properties (i) and (ii) of its framework. The source's discounting conditions [6] state $w_{t, 1} > \delta$ for each period $t$.

## Depends on

- [Linear compensation deters one-period group deviations](linear-compensation-deters-one-period-group-deviations.md)

## Proof depends on

- [Linear compensation deters one-period group deviations](linear-compensation-deters-one-period-group-deviations.md)

## Proof outline

Proof steps:

- *Proof step.* Apply the assumed group form of cost sensitivity at liabilities that sum to $Q^\star$ but differ from the targets, including when some members contribute above their liabilities while others fall short.
- *Proof step.* The quantitative one-period comparison: a period of joint shortfall $x$ gains at most $x(\gamma^\star - \beta_G)$, costs at least $x(\gamma^\star - \beta_G)/\delta$ in the next period, and leaves all later liabilities unchanged.
- *Proof step.* The finite-deviation induction under the weight-ratio condition.
- *Proof step.* The two-case infinite-deviation argument with the lower bound on joint costs $C^{\min}_G$.

## Expansion

A good expansion states this goal for the candidate model, the [public good game with a cost sensitivity at the target](public-good-game-with-a-cost-sensitivity-at-the-target.md), linking the pages for the liabilities, linear compensation and $\beta_G$. It says for which strategies of $G$ the discounted payoffs converge, and it proves the goal along the outline above, with the [result for one period](linear-compensation-deters-one-period-group-deviations.md) as one step. Separately, a good expansion gives an argument for sequences of deviations of the group of all $n$ players, which the source's strong Nash conclusion also needs; for one period this is item 4 of the page on one period.

## Remarks

The source's claims beyond the statement above. Heitzig, Lessmann and Zou (Results, "The strategy of Linear Compensation (LinC)", pp. 4–5, footnote 7, and Appendix) conclude that when all players apply linear compensation, the profile is a strong Nash equilibrium in every subgame. That conclusion also covers deviations of the group of all $n$ players, which this goal does not.

## Sources

- J. Heitzig, K. Lessmann and Y. Zou, "Self-enforcing strategies to deter free-riding in the climate change mitigation game and other repeated public good games", *Proceedings of the National Academy of Sciences* 108(38):15739–15744, 2011, <https://doi.org/10.1073/pnas.1106265108>; authors' final draft as accepted for publication in PNAS on 25 July 2011, hosted by the authors' institute (article page = PDF page − 1): Results, "The strategy of Linear Compensation (LinC)", pp. 4–5, with footnote 7, p. 5; Appendix, "Why infinite sequences of deviations do not pay", conditions [6] and bound [7], p. 6.

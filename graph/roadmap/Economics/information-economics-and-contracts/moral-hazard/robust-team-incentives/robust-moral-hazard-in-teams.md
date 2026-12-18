# Robust moral hazard in teams

A principal motivates agents $i = 1, \dots, I$ whose joint output $y$ lies in a finite set $Y$, with value $v(y)$, a worst output $y_0$ with $v(y_0) = \min v(Y) = 0$, and $\max v(Y) > 0$. A *technology* $(A, c, F)$ consists of a finite set of action profiles $A = \prod_i A_i$, costs $c_i(a_i) \ge 0$ depending only on agent $i$'s own action, and output distributions $F(a) \in \Delta(Y)$. A *contract* is $w : Y \to \mathbb{R}_+^I$ (limited liability); it is *budget balanced* if $\sum_i w_i(y) = v(y)$ for all $y$. Agent $i$'s payoff is $\mathbb{E}_{F(a)}[w_i(y)] - c_i(a_i)$ and the principal's is $v(y) - \sum_i w_i(y)$.

The agents know the true technology; the principal knows only a *known technology* $(A^0, c^0, F^0)$, which contains a zero-cost action for each agent, and considers possible every finite technology $A \supseteq A^0$ that agrees with it on $A^0$. For a contract $w$ and technology $A$, let $E(w, A)$ be the mixed Nash equilibria of the induced game, and

$$
S(w, A) = \max_{\sigma \in E(w, A)} \mathbb{E}_{F(\sigma)}\Bigl[v(y) - \sum_a \sigma(a) \sum_i c_i(a_i)\Bigr], \qquad V(w, A) = \max_{\sigma \in E(w, A)} \mathbb{E}_{F(\sigma)}\Bigl[v(y) - \sum_i w_i(y)\Bigr];
$$

The contract's *surplus guarantee* and *profit guarantee* are $S(w) = \inf_{A \supseteq A^0} S(w, A)$ and $V(w) = \inf_{A \supseteq A^0} V(w, A)$.

A contract *aligns the agents' interests* if for all agents $i, j$ and all distributions $F, G$ on $Y$, $\mathbb{E}_F[w_i(y)] > \mathbb{E}_G[w_i(y)]$ implies $\mathbb{E}_F[w_j(y)] \ge \mathbb{E}_G[w_j(y)]$.

## Depends on

- [Team Outputs](team-outputs.md)
- [Team Contract](team-contract.md)
- [Budget Balanced](budget-balanced.md)
- [Expected Pay](expected-pay.md)
- [Team Technology](team-technology.md)
- [Known Technology](known-technology.md)
- [Technology Extension](technology-extension.md)
- [Agent Payoff](agent-payoff.md)
- [Principal Payoff](principal-payoff.md)
- [Induced Payoffs](induced-payoffs.md)
- [Profile Prob](profile-prob.md)
- [Mixture Weights](mixture-weights.md)
- [Nash Equilibria](nash-equilibria.md)
- [Surplus Objective](surplus-objective.md)
- [Profit Objective](profit-objective.md)
- [Surplus Value](surplus-value.md)
- [Profit Value](profit-value.md)
- [Surplus Guarantee](surplus-guarantee.md)
- [Profit Guarantee](profit-guarantee.md)
- [Aligns Agents Interests](aligns-agents-interests.md)

## Proof depends on

None: a definition has no proof.

## Sources

- T. Dai and J. Toikka, "Robust incentives for teams", *Econometrica* 90(4) (2022), 1583–1613, <https://doi.org/10.3982/ecta16280>: Section 2 (model, guarantees $S(w)$ and $V(w)$) and Definition 3.1. Read in the published version.


# Market equilibrium with alternating-offer wage bargaining

In the [on-the-job search economy](on-the-job-search-economy-with-a-given-wage-distribution.md), a worker and a firm who meet set a wage, fixed for the duration of the match, by the following game in artificial time $t = 1, 2, 3, \dots$ with breakdown probability $\delta \in (0, 1)$, treating $F$, and hence $E$, $U$ and $J$, as given. In each odd stage the firm offers a wage $w$; if the worker accepts, production starts with payoffs $E(w)$ to the worker and $J(w)$ to the firm. If she rejects, negotiations break down with probability $\delta$, leaving the worker with $U$ and the firm with $0$; otherwise the next, even, stage starts, in which the worker demands a wage that the firm accepts or rejects, rejection again leading to breakdown with probability $\delta$ and otherwise to the next odd stage. A worker who meets a new firm while employed chooses between employers with no recall and bargains anew with a new employer; if she stays, her wage is unchanged.

A strategy of a player in this game specifies an action (an offer, or acceptance or rejection) after every history of offers and responses, and a *subgame perfect equilibrium* is a pair of strategies such that after every history each player's continuation strategy maximizes that player's expected payoff given the other's. An assignment of wages $W(j)$ to firms, inducing the distribution $F$, is a *market equilibrium* if for every $\varepsilon > 0$ and every firm $j$ there is $\delta > 0$ such that the bargaining game with breakdown probability $\delta$ has a subgame perfect equilibrium whose agreed wage lies within $\varepsilon$ of $W(j)$.

## Depends on

- [On-the-job search economy with a given wage distribution](on-the-job-search-economy-with-a-given-wage-distribution.md)

Subgame perfection is defined on this page for the bargaining game itself; the graph's subgame-perfection pages concern finite perfect-information trees and do not cover this infinite game with breakdown risk.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- R. Shimer, "On-the-job search and strategic bargaining", *European Economic Review* 50(4):811–830, 2006, <https://doi.org/10.1016/j.euroecorev.2006.01.008>: Section 2.2 (wage bargaining protocol, the alternating-offer game with exogenous risk of breakdown, and the definition of market equilibrium).

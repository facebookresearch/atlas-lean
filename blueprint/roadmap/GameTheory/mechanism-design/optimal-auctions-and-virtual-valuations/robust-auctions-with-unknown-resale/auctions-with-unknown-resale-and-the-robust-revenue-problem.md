# Auctions with unknown resale and the robust revenue problem

There are $n \ge 2$ bidders; bidder $i$'s value $\theta_i \in [0,1]$ is drawn from a distribution $F_i$ with a continuous strictly positive density $f_i$, independently across bidders. Allocations are $x \in X = \{x \in [0,1]^n : \sum_i x_i \le 1\}$. An auction is $\Gamma = \langle M, \chi, \psi \rangle$ with measurable message spaces $M_i$ containing a non-participation message $\varnothing$, a measurable allocation rule $\chi : \prod_i M_i \to X$ and a measurable payment rule $\psi : \prod_i M_i \to \mathbb{R}^n$, with $\chi_i(m) = \psi_i(m) = 0$ whenever $m_i = \varnothing$. A *resale procedure* is a tuple of measurable functions $v_i(x;\theta)$, bidder $i$'s post-resale payoff from the auction allocation $x$ at the value profile $\theta$, net of auction payments, satisfying feasibility $\sum_i v_i(x;\theta) \le (\max_i \theta_i)\sum_i x_i$ and individual rationality $v_i(x;\theta) \ge \theta_i x_i$. The auction and the resale procedure induce a Bayesian game with payoffs $v_i(\chi(m);\theta) - \psi_i(m)$; $\mathrm{Rev}(\Gamma, v)$ is the supremum of the seller's expected revenue over its Bayes–Nash equilibria, $-\infty$ if there is none. The *robust revenue problem* is $\max_\Gamma \inf_v \mathrm{Rev}(\Gamma, v)$; in the *must-sell* variant only equilibria that sell with probability one count. The *Bertrand resale procedure* is

$$v_i(x;\theta) = \max\{\theta_i, \theta_{(2)}\}\,x_i + \max\{0, \theta_i - \theta_{(2)}\}\sum_{j \neq i} x_j,$$

where $\theta_{(2)}$ is the second-highest value: losers bid for the object after the auction, and a winner who is not the highest-value bidder sells to that bidder at $\theta_{(2)}$. It is feasible with equality and individually rational.

## Depends on

None.

## Proof depends on

None.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 2 (setup, constraints (1)–(2), problem (3)) and Section 3 (resale procedure (8)).

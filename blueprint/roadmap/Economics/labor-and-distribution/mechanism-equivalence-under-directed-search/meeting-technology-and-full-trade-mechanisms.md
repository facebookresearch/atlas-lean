
# Meeting technologies and full-trade selling mechanisms

Homogeneous sellers each own one unit of a good that every buyer values at $1$ (the valuation is normalized to one); a trade at transfer $t$ gives the buyer $1 - t$ and the seller $t$, and no trade gives both $0$. In a market with buyer–seller ratio $\lambda > 0$, a seller meets exactly $n$ buyers with probability $P_n(\lambda)$ ($n = 0, 1, 2, \dots$), and a buyer is in a meeting with exactly $n$ buyers (himself included) with probability $Q_n(\lambda)$ ($n \ge 1$), where $Q_0(\lambda) = 1 - \sum_{n \ge 1} Q_n(\lambda)$ is the probability that he meets no seller. These *meeting technologies* satisfy the consistency condition

$$n\, P_n(\lambda) = \lambda\, Q_n(\lambda) \qquad (n \ge 1),$$

and $0 < P_0(\lambda) < 1$. Each $P_n$ is twice differentiable, and the source's first-order stochastic dominance conditions (2) and the strict convexity of $P_0$ (3) hold.

A selling *mechanism* $m$ specifies, for each number $n \ge 1$ of buyers who meet the seller, an expected payoff $\pi^m_n$ for the seller and an expected payoff $u^m_n$ for each of the $n$ buyers, with $\pi^m_n + n u^m_n \le 1$. It is a *full-trade* mechanism if $\pi^m_n + n u^m_n = 1$ for every $n \ge 1$. At buyer–seller ratio $\lambda$, assuming the series below converge absolutely, the seller's expected payoff and each buyer's expected payoff are

$$\Pi(m, \lambda) = \sum_{n \ge 1} P_n(\lambda)\, \pi^m_n, \qquad U(m, \lambda) = \sum_{n \ge 1} Q_n(\lambda)\, u^m_n.$$

## Depends on

None: the definition is stated directly in terms of real numbers, functions, sets and measures; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- J. Eeckhout and P. Kircher, "Sorting versus screening: search frictions and competing mechanisms", *Journal of Economic Theory* 145(4):1354–1385, 2010, <https://doi.org/10.1016/j.jet.2010.01.005>: Section 2.1 (the model with homogeneous buyers, meetings, the consistency condition (1), mechanisms and their payoffs) and Section 2.2 (full-trade mechanisms; the normalization of the valuation to one used there and in Proposition 1).

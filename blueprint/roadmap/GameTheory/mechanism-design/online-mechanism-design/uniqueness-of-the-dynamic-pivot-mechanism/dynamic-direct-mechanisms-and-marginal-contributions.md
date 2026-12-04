# Dynamic direct mechanisms and marginal contributions

In the independent private-values, infinite-horizon model of [the dynamic pivot mechanism](../the-dynamic-pivot-dynamic-vcg-mechanism.md), with allocations $a_t$ in a finite set $A$, states $\theta_{it} \in \Theta_i$ following independent Markov kernels $F_i(\cdot\,; \theta_{it}, a_t)$, flow utilities $v_i(a_t, \theta_{it}) - p_{it}$ and discount factor $\delta \in (0, 1)$, let $W(\theta_t)$ be the optimal expected discounted total value from state $\theta_t$ and $W_{-i}(\theta_t)$ the optimal value of the agents other than $i$, with efficient policies $a^*$ and $a^*_{-i}$. Agent $i$'s *marginal contribution* is $M_i(\theta_t) = W(\theta_t) - W_{-i}(\theta_t)$, and its *flow marginal contribution* $m_i$ satisfies

$$
M_i(\theta_t) = m_i(\theta_t) + \delta\, \mathbb E\, M_i(\theta_{t+1}),
$$

the expectation taken under the efficient allocation. The dynamic pivot transfer is $p_i^*(\theta_t) = v_i(a^*_t, \theta_{it}) - m_i(\theta_t)$.

A *dynamic direct mechanism* $\{a^*_t, p_t\}$ asks every agent to report its state in every period, implements $a^*$ on the reports, and charges transfers $p_{it}(h_t, r_t)$ that may depend on the public history $h_t$ of reports and allocations. It is *ex post incentive compatible and individually rational* if, after every history, truthful reporting is a best response whatever the other agents' current states, and each agent's continuation payoff is at least that of opting out permanently while the efficient policy $a^*_{-i}$ is run for the others. $V_i$ denotes agent $i$'s continuation value under truthful reporting.

## Depends on

- [The dynamic pivot (dynamic VCG) mechanism](../the-dynamic-pivot-dynamic-vcg-mechanism.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Juuso Välimäki, "The Dynamic Pivot Mechanism", Econometrica 78(2) (2010), 771–789, doi:10.3982/ECTA7260, Section 2 and Section 4, equations (1) and (5)–(7) (pp. 774–779).

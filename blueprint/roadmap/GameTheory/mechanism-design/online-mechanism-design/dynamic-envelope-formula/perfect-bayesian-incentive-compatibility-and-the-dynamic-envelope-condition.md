# Perfect Bayesian incentive compatibility and the dynamic envelope condition

In a regular dynamic environment, a direct mechanism $\langle\chi,\psi\rangle$ asks each agent to report a type from $\Theta_{it}$ in every period, discloses to him nothing beyond his own allocation, and has the agents report truthfully on the equilibrium path. A reporting strategy is *on-path truthful* if it reports the true current type after every truthful report history. An *on-path truthful perfect Bayesian equilibrium* is an on-path truthful strategy profile with a belief system in which each agent's beliefs about the others' past types do not depend on his own true types, assign probability one to the others having reported truthfully, follow Bayes' rule on positive-probability events, and make each agent's strategy optimal at every information set. The choice rule is *perfect Bayesian incentive compatible* (PBIC) if its direct mechanism has such an equilibrium.

Write $\Gamma(\chi)$ for the set of belief systems that satisfy the three belief conditions above when the agents report truthfully (beliefs independent of the agent's own true types, probability one on the others' truthful reports, Bayes' rule on positive-probability events). Given $\Gamma \in \Gamma(\chi)$, let $V^{\langle\chi,\psi\rangle,\Gamma}_{is}(\theta^{s-1}, \theta_{is})$ be agent $i$'s expected payoff

$$
\mathbb{E}[U_i(\chi(\tilde\theta), \tilde\theta) + \sum_t \delta^t \psi_{it}(\tilde\theta)]
$$

at the truthful history with report history $\theta^{s-1}$ and current type $\theta_{is}$, and define the *impulse responses*

$$I_{i,(s),t}(\theta^t_i, x^{t-1}_i) = \mathbb{E}\Big[ \frac{\partial Z_{i,(s),t}(\theta^s_i, x^{t-1}_i, \tilde\varepsilon^t_i)}{\partial \theta_{is}} \,\Big|\, Z^t_{i,(s)}(\theta^s_i, x^{t-1}_i, \tilde\varepsilon^t_i) = \theta^t_i \Big].$$

The choice rule with $\Gamma$ satisfies the *dynamic envelope condition* ICFOC$_{i,s}$ if, for every $\theta^{s-1}$, $V^{\langle\chi,\psi\rangle,\Gamma}_{is}(\theta^{s-1}, \cdot)$ is Lipschitz continuous with derivative given almost everywhere by

$$\frac{\partial V^{\langle\chi,\psi\rangle,\Gamma}_{is}(\theta^{s-1}, \theta_{is})}{\partial \theta_{is}} = \mathbb{E}\Big[ \sum_{t \ge s} I_{i,(s),t}\big(\tilde\theta^t_i, \chi^{t-1}_i(\tilde\theta)\big)\, \frac{\partial U_i(\tilde\theta, \chi(\tilde\theta))}{\partial \theta_{it}} \Big],$$

the expectation taken from agent $i$'s perspective at that history. The choice rule satisfies ICFOC if some belief system $\Gamma \in \Gamma(\chi)$ makes ICFOC$_{i,s}$ hold for all agents and periods.

## Depends on

- [Regular dynamic environment](regular-dynamic-environment.md)

## Proof depends on

None.

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 3 (Conditions B(i)–B(ii), Definition 2) and Section 3.1 (Definition 3, formulas (1)–(2)).

# The principal's dynamic mechanism design problem

In a [regular dynamic environment](../dynamic-envelope-formula/regular-dynamic-environment.md), add a principal, labeled agent $0$, whose payoff is $U_0(\theta, x) - \sum_{i=1}^n \sum_{t \ge 0} \delta^t p_{it}$ for a function $U_0 : \Theta \times X \to \mathbb{R}$. Assume that each agent's initial type $\theta_{i0}$ has a distribution $F_{i0}$ with a density $f_{i0}$ that is positive almost everywhere on $\Theta_{i0}$, that $\underline\theta_{i0} > -\infty$, and that $U_0(\tilde\theta, \chi(\tilde\theta))$ is integrable for the allocation rules considered. Write $\eta_{i0} = f_{i0}/(1 - F_{i0})$ for the hazard rate of agent $i$'s initial type.

The principal offers a mechanism in period $0$, after each agent has observed his initial type; each agent accepts it or rejects it for a reservation payoff of $0$. The principal's problem is to choose a choice rule $\langle\chi,\psi\rangle$ that is [perfect Bayesian incentive compatible](../dynamic-envelope-formula/perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md) and satisfies the participation constraints

$$V^{\langle\chi,\psi\rangle}_{i0}(\theta_{i0}) \ge 0 \quad \text{for all } i = 1, \dots, n \text{ and } \theta_{i0} \in \Theta_{i0}, \tag{11}$$

where $V^{\langle\chi,\psi\rangle}_{i0}(\theta_{i0})$ is agent $i$'s expected payoff from truthful reporting given his initial type, so as to maximize

$$
\mathbb{E}\big[U_0(\tilde\theta, \chi(\tilde\theta)) - \sum_{i=1}^n \sum_{t \ge 0} \delta^t \psi_{it}(\tilde\theta^t)\big]
$$

; a solution is an *optimal mechanism*. Participation constraints in later periods are omitted: with quasilinear utility and unlimited transfers, a bond posted on acceptance and repaid later makes quitting unprofitable. The *expected dynamic virtual surplus* of an allocation rule $\chi$ is

$$\mathrm{VS}(\chi) = \mathbb{E}\Big[\sum_{i=0}^{n} U_i(\tilde\theta, \chi(\tilde\theta)) - \sum_{i=1}^{n} \frac{1}{\eta_{i0}(\tilde\theta_{i0})} \sum_{t \ge 0} I_{i,(0),t}\big(\tilde\theta^t_i, \chi^{t-1}_i(\tilde\theta)\big)\,\frac{\partial U_i(\tilde\theta, \chi(\tilde\theta))}{\partial \theta_{it}}\Big],$$

with $I_{i,(0),t}$ the impulse responses of agent $i$'s type process.

## Depends on

- [Regular dynamic environment](../dynamic-envelope-formula/regular-dynamic-environment.md)
- [Perfect Bayesian incentive compatibility and the dynamic envelope condition](../dynamic-envelope-formula/perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md)

## Proof depends on

None.

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 4, the principal, the participation constraints (11), footnote 33 and the standing assumptions (pp. 626–627), and the virtual surplus (13) (p. 627).

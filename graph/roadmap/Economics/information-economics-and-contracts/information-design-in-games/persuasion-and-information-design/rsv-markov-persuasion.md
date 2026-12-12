# Renault–Solan–Vieille optimal dynamic information provision

When the state follows a Markov chain and a myopic receiver acts each period, the greedy policy that maximizes the current chance of the sender's preferred action is optimal in homothetic environments but can fail in general.

**Setting.** A finite irreducible Markov chain $(\omega_t)$ with transition matrix $P$ and invariant law $m$. Each period a myopic receiver takes action $1$ iff her belief lies in the acceptance region $A=\{\mu:\mu\cdot u\ge0\}$ for a fixed vector $u$, and $0$ otherwise. The sender gets $1$ whenever action $1$ is taken, discounts by $\delta\in(0,1)$, and commits to a dynamic information policy.

**Definition (greedy policy).** In each period the greedy policy maximizes the current probability of a posterior in $A$ and, among the maximizing splits, chooses the least informative one in the Blackwell order. In particular it reveals nothing when the predicted belief is in $A$.

**Theorem (Renault, Solan and Vieille 2017).** With two states the greedy policy is optimal for every initial belief and discount factor. In the renewal model, $\mu P=(1-\lambda)\mu+\lambda m$, it is optimal for initial beliefs in the region specified by the paper; it need not be optimal at every initial belief. The paper gives a three-state renewal-chain counterexample when irreducibility is not imposed.

## Expansion

- Write the sender's problem as a dynamic program on beliefs, with the next predicted belief equal to the current posterior times $P$.
- In homothetic environments, show the greedy value function is concave along the relevant splits and satisfies the Bellman equation.
- Construct a three-state counterexample in which sacrificing current acceptance yields more acceptance later.

## Depends on

- [Dynamic information policy](dynamic-information-policy.md)

## Proof depends on

- [Dynamic information policy](dynamic-information-policy.md)

## Sources

- [Renault, J., Solan, E. and Vieille, N. (2017). Optimal dynamic information provision. Games and Economic Behavior 104, 329–349](https://doi.org/10.1016/j.geb.2017.04.010)

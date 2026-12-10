# Approximate implementability

In [the orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md), with the payoff separable as

$$
\tilde u(\theta^T, a^T, x^T) = \sum_{t=0}^T \tilde u_t(\theta_t, a_t, x^t),
$$

a decision–action rule $(\tilde x, \tilde a)$, with $\tilde x_t : \Theta^t \to X_t$ and $\tilde a_t : \Theta^t \to A_t$, is *approximately implementable* if for every $\delta > 0$ there is a payment rule $\tilde p : \Theta^T \times S^T \to \mathbb{R}$ such that, for every initial type $\theta_0$,

$$
\mathbb{E}\Big[\sum_{t=0}^T \tilde u_t\big(\theta_t, \tilde a_t(\theta^t), \tilde x^t(\theta^t)\big) - \tilde p(\theta^T, s^T) \,\Big|\, \theta_0\Big] \ \ge\ \Pi_0(\theta_0) - \delta ,
$$

where the expectation is under truthful reporting and the recommended actions, and $\Pi_0(\theta_0)$ is the supremum, over all reporting and action strategies of the agent, of her expected payoff in the direct mechanism $(\tilde x, \tilde a, \tilde p)$ given $\theta_0$. Truthful reporting and obedience are then within $\delta$ of optimal for every initial type.

## Depends on

- [The orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md)

## Proof depends on

None: a definition has no proof.

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 4.2, Definition 1 and eq. (9), p. 125, where $\Pi_0(\theta_0)$ is called the agent's equilibrium payoff with initial type $\theta_0$. Read in the published version (open access).

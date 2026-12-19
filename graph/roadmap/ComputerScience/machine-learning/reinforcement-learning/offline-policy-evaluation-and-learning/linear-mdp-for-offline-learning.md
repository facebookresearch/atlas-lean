# Linear MDP with an integral bound on the transition measures

Use the episodic setting of pessimistic value iteration, with measurable state and action spaces $S$ and $A$ and positive integer horizon $H$. At stage $h\in\{1,\ldots,H\}$, let $J_h(\cdot\mid x,a)$ be the joint law of the reward and next state at state $x$ and action $a$, a probability kernel from $S\times A$ to $[0,1]\times S$. For every measurable $D\subseteq S$, the next-state marginal and the mean reward are given by

$$
\mathcal P_h(D\mid x,a)=J_h([0,1]\times D\mid x,a),
\qquad m_h(x,a)=\int_{[0,1]\times S} r\,J_h(dr,dx'\mid x,a).
$$

The joint law is part of the process. It need not be a product of its marginals.

In the linear MDP of Jin, Yang and Wang, a known feature map $\phi:S\times A\to\mathbb R^d$ has $\|\phi(x,a)\|_2\le 1$ everywhere, with $d$ a positive integer. For each $h$ there are an unknown vector $\theta_h\in\mathbb R^d$ and a vector $\mu_h$ of $d$ unknown signed measures on $S$ such that, for every $(x,a)$,

$$
\mathcal P_h(\cdot\mid x,a)=\phi(x,a)^\top\mu_h(\cdot),
\qquad m_h(x,a)=\phi(x,a)^\top\theta_h.
$$

The normalization is

$$
\|\theta_h\|_2\le\sqrt d,\qquad
\int_S\|\mu_h(x')\|_2\,dx'\le\sqrt d.
$$

Here $dx'$ denotes a common reference measure and $\mu_h(x')$ is the vector of densities of the signed measures with respect to it. With counting measure the integral is a sum. The norm is taken **inside** the integral, not on the vector of total masses. For a bounded measurable $V:S\to\mathbb R$, the Bellman backup is

$$
(\mathbb B_h V)(x,a)=m_h(x,a)+\int_S V(x')\,\mathcal P_h(dx'\mid x,a).
$$

## Depends on

- [Pessimistic value iteration](pessimistic-value-iteration.md)
- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic policy](../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)

## Proof depends on

None.

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, §2.1, (2.3) and (2.4), §2.2, Definition 2.1, (2.7) (joint law), and §4.2, Definition 4.3, (4.4). See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), §4.2, Definition 4.3.

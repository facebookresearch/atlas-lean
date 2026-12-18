# Linear MDP with an integral bound on the transition measures

Use the episodic setting of pessimistic value iteration. The state and action spaces are $S$ and $A$, the horizon is a positive integer $H$, and the reward $r_h$ at stage $h\in\{1,\ldots,H\}$ lies in $[0,1]$. Write $\mathcal P_h$ for the next-state kernel and $m_h(x,a)$ for the mean reward at state $x$ and action $a$.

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

## Proof depends on

None.

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, §2.1, (2.3), (2.4), and §4.2, Definition 4.3, (4.4). See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), §4.2, Definition 4.3.

# Episodic MDP with total reward in the unit interval

Let $\mathcal{S}$ be a measurable
space of states, $\mathcal{A}$ a set of actions and $H \in \mathbb{N}$. An episodic Markov decision
process $(\mathcal{S}, \mathcal{A}, P, R, H, P_1)$ with total reward in $[0, 1]$ consists of an
initial distribution $P_1$, a probability measure on $\mathcal{S}$, and, for every pair
$(s, a) \in \mathcal{S} \times \mathcal{A}$, a transition law $P(\cdot \mid s, a)$, a probability
measure on $\mathcal{S}$, and a reward law $R(\cdot \mid s, a)$, a probability measure on $[0, 1]$,
such that under every policy the total reward $r_1 + \dots + r_H$ lies in $[0, 1]$ almost surely.
A policy is a sequence of maps $\pi_h : \mathcal{S} \to \mathcal{A}$; under it $s_1 \sim P_1$ and,
for $h = 1, \dots, H$, the action is $a_h = \pi_h(s_h)$, and the reward
$r_h \sim R(\cdot \mid s_h, a_h)$ and the next state $s_{h+1} \sim P(\cdot \mid s_h, a_h)$ are drawn
independently. Almost surely is read stage by stage: for almost every $s_1$, almost every $r_1$ and
almost every $s_2$, and so on up to almost every $r_H$ and $s_{H+1}$, the sum
$r_1 + \dots + r_H$ lies in $[0, 1]$. No measurability in $(s, a)$ is asked of the laws.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Section 2, which assumes the bound on the total reward in all MDPs of interest and under all policies $\pi : \mathcal{S} \times [H] \to \mathcal{A}$.

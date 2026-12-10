# Trajectory law of a stationary stochastic policy

Let $M$ be a Markov decision process with
finitely many states $S$ and actions $A$ and transition probabilities $P(s' \mid s, a)$ that are
nonnegative and sum to $1$ over $s'$, let $\mu$ be a probability mass function on $S$, let $\pi$ be
a stationary stochastic policy and let $H \in \mathbb{N}$. The trajectory law $(\mu, \pi)$ is the
law of the states and actions $(s_1, a_1, \ldots, s_H, a_H, s_{H+1})$ when $s_1 \sim \mu$ and, for
$t = 1, \ldots, H$, $a_t \sim \pi(\cdot \mid s_t)$ and $s_{t+1} \sim P(\cdot \mid s_t, a_t)$: the
average against $\mu$, over the initial state, of the finite trajectory laws of $\pi$ read as a
history-dependent policy that draws its action from $\pi(\cdot \mid s)$ after any history ending in
a state $s$, with a history read as its sequences of states and of actions. Steps are indexed from
$0$: a point of the law is a pair of a sequence of $H + 1$ states and a sequence of $H$ actions.

## Sources

- N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement Learning*, ICML 2016, arXiv:1511.03722v3, §3.1.

# MDP homomorphisms and policy lifting

An MDP homomorphism maps states and state-dependent actions of a ground MDP onto an abstract MDP while preserving rewards and block transition probabilities, enabling abstract policies to lift back to the ground MDP.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ and $\bar{\mathcal{M}} = (\bar{S}, \bar{A}, \bar{P}, \bar{r}, \gamma)$ be finite Markov decision processes sharing the discount factor $\gamma \in [0, 1)$.

A **Ravindran–Barto MDP homomorphism** $h = (f, \{g_s\}_{s \in S})$ from $\mathcal{M}$ to $\bar{\mathcal{M}}$ consists of a surjection $f : S \to \bar{S}$ and, for each $s \in S$, a surjection $g_s : A \to \bar{A}$ such that for all $s \in S$, $a \in A$, and $\bar{s}' \in \bar{S}$:

1. **Reward preservation.** $\bar{r}(f(s), g_s(a)) = r(s, a)$.
2. **Block transition preservation.**

$$
\bar{P}(\bar{s}' \mid f(s), g_s(a)) = \sum_{s' \in f^{-1}(\bar{s}')} P(s' \mid s, a).
$$

Given any stationary stochastic policy $\bar{\pi}$ on $\bar{\mathcal{M}}$, a stationary policy $\pi$ on $\mathcal{M}$ is a **lifted policy** of $\bar{\pi}$ under $h$ if for every $s \in S$ and every $\bar{a} \in \bar{A}$, $\sum_{a \in g_s^{-1}(\bar{a})} \pi(a \mid s) = \bar{\pi}(\bar{a} \mid f(s))$ (for instance, distributing $\bar{\pi}(\bar{a} \mid f(s))$ uniformly over the nonempty fiber $g_s^{-1}(\bar{a})$).

## Depends on

- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Probabilistic bisimulation equivalence on Markov decision processes](mdp-probabilistic-bisimulation-equivalence.md)

## Proof depends on

- [Markov decision process](../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Probabilistic bisimulation equivalence on Markov decision processes](mdp-probabilistic-bisimulation-equivalence.md)

## Sources

- B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*, Abstraction, Reformulation and Approximation (SARA 2002), Lecture Notes in Computer Science 2371, Springer, 2002, 196–211, Definition 1. <https://doi.org/10.1007/3-540-45622-8_15>

# Optimal value equivalence and policy lifting under MDP homomorphisms

Under a surjective MDP homomorphism $h = (f, \{g_s\})$, the ground and abstract optimal $Q$-values and $V$-values match identically, and every lift of an optimal abstract policy is optimal in the ground MDP.

Let $h = (f, \{g_s\}_{s \in S}) : \mathcal{M} \to \bar{\mathcal{M}}$ be a surjective MDP homomorphism between finite discounted MDPs with $\gamma \in [0, 1)$, and let $(Q^*_{\mathcal{M}}, V^*_{\mathcal{M}})$ and $(Q^*_{\bar{\mathcal{M}}}, V^*_{\bar{\mathcal{M}}})$ denote their optimal action-value and state-value functions.

Then:

1. **Optimal value equivalence.** For every $s \in S$ and $a \in A$,

$$
Q^*_{\mathcal{M}}(s, a) = Q^*_{\bar{\mathcal{M}}}\bigl(f(s),\, g_s(a)\bigr), \qquad V^*_{\mathcal{M}}(s) = V^*_{\bar{\mathcal{M}}}\bigl(f(s)\bigr).
$$

2. **Lifted policy evaluation and optimality.** For any stationary policy $\bar{\pi}$ on $\bar{\mathcal{M}}$ and any lifted policy $\pi$ on $\mathcal{M}$, $V^\pi_{\mathcal{M}}(s) = V^{\bar{\pi}}_{\bar{\mathcal{M}}}(f(s))$ for all $s \in S$. In particular, if $\bar{\pi}^*$ is optimal in $\bar{\mathcal{M}}$, then every lifted policy $\pi^*$ of $\bar{\pi}^*$ is optimal in $\mathcal{M}$.

**Proof outline.** Define $W(s) = V^*_{\bar{\mathcal{M}}}(f(s))$. For any $s \in S$ and $a \in A$, $\sum_{s'} P(s' \mid s, a) W(s') = \sum_{\bar{s}'} \bar{P}(\bar{s}' \mid f(s), g_s(a)) V^*_{\bar{\mathcal{M}}}(\bar{s}')$. Since $g_s : A \to \bar{A}$ is surjective and $\bar{r}(f(s), g_s(a)) = r(s, a)$, taking $\max_{a \in A}$ reproduces $\max_{\bar{a} \in \bar{A}}$, so $W$ satisfies the ground Bellman optimality equation; uniqueness of the fixed point yields $V^*_{\mathcal{M}} = W$.

## Depends on

- [MDP homomorphisms and policy lifting](mdp-homomorphism-and-action-lifting.md)
- [Optimal value of a discounted Markov decision process](../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Proof depends on

- [MDP homomorphisms and policy lifting](mdp-homomorphism-and-action-lifting.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)

## Sources

- B. Ravindran and A. G. Barto, *Model minimization in hierarchical reinforcement learning*, Abstraction, Reformulation and Approximation (SARA 2002), Lecture Notes in Computer Science 2371, Springer, 2002, 196–211, Theorems 1–2. <https://doi.org/10.1007/3-540-45622-8_15>

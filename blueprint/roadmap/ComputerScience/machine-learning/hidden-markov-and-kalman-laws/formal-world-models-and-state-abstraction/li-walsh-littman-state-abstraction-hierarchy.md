# Li–Walsh–Littman hierarchy of exact MDP state abstractions

The Li–Walsh–Littman classification defines four progressively coarser exact state-abstraction criteria on a finite MDP: model-irrelevance (bisimulation), $Q^*$-irrelevance, $a^*$-irrelevance, and $\pi^*$-irrelevance.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite discounted MDP ($\gamma \in [0, 1)$), and let $\phi : S \to \bar{S}$ be a surjective state abstraction map. Fix a positive weighting $w : S \to (0, 1]$ summing to $1$ on each nonempty fiber $\phi^{-1}(\bar{s})$, defining the induced abstract MDP $\mathcal{M}_\phi$ with $\bar{r}(\bar{s}, a) = \sum_{s \in \phi^{-1}(\bar{s})} w(s) r(s, a)$ and $\bar{P}(\bar{s}' \mid \bar{s}, a) = \sum_{s \in \phi^{-1}(\bar{s})} w(s) \sum_{s' \in \phi^{-1}(\bar{s}')} P(s' \mid s, a)$.

Following Li, Walsh, and Littman (2006) and Abel, Hershkowitz, and Littman (2016), $\phi$ belongs to one of four nested exact abstraction classes when for all $s_1, s_2 \in S$ with $\phi(s_1) = \phi(s_2)$:

1. **Model-irrelevance ($\phi_{\mathrm{model}}$):** $r(s_1, a) = r(s_2, a)$ and $\sum_{s' \in \phi^{-1}(\bar{s}')} P(s' \mid s_1, a) = \sum_{s' \in \phi^{-1}(\bar{s}')} P(s' \mid s_2, a)$ for all $a \in A$ and $\bar{s}' \in \bar{S}$ (exact probabilistic bisimulation).
2. **$Q^*$-irrelevance ($\phi_{Q^*}$):** $Q^*(s_1, a) = Q^*(s_2, a)$ for all $a \in A$.
3. **$a^*$-irrelevance ($\phi_{a^*}$):** $s_1$ and $s_2$ share an optimal action $a^* \in A$ with $Q^*(s_1, a^*) = V^*(s_1)$ and $Q^*(s_2, a^*) = V^*(s_2)$, and $V^*(s_1) = V^*(s_2)$.
4. **$\pi^*$-irrelevance ($\phi_{\pi^*}$):** $s_1$ and $s_2$ share an optimal action $a^* \in A$ (without requiring $V^*(s_1) = V^*(s_2)$).

These four predicates define the canonical hierarchy of exact MDP state-abstraction classes.

## Depends on

- [Optimal value equivalence and policy lifting under MDP homomorphisms](mdp-homomorphism-optimal-value-equivalence.md)
- [Optimal value of a discounted Markov decision process](../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Proof depends on

- [Optimal value equivalence and policy lifting under MDP homomorphisms](mdp-homomorphism-optimal-value-equivalence.md)
- [Optimal value of a discounted Markov decision process](../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Sources

- D. Abel, D. E. Hershkowitz, and M. L. Littman, *Near optimal behavior via approximate state abstraction*, Proceedings of the 33rd International Conference on Machine Learning (ICML 2016), PMLR 48, 2915–2923, Section 2 (reviewing Li–Walsh–Littman exact hierarchy). <https://proceedings.mlr.press/v48/abel16.pdf>

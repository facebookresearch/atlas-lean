# Li–Walsh–Littman hierarchy of exact MDP state abstractions

The Li–Walsh–Littman classification defines five exact state-abstraction criteria on a finite MDP. This page states four of them, progressively coarser: model-irrelevance (bisimulation), $Q^*$-irrelevance, $a^*$-irrelevance, and $\pi^*$-irrelevance.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a discounted MDP with finitely many states $S$, finitely many actions $A$ (at least one), real rewards $r(s, a)$, transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s' \in S$ for every state $s$ and action $a$, and discount $\gamma \in [0, 1)$, and let $\phi : S \to \bar{S}$ be a surjective state abstraction map. Fix a weighting $w : S \to [0, 1]$ summing to $1$ on each nonempty fiber $\phi^{-1}(\bar{s})$, defining the induced abstract MDP $\mathcal{M}_\phi$ on the states $\bar{S}$, with the same actions $A$ and the same discount $\gamma$, by $\bar{r}(\bar{s}, a) = \sum_{s \in \phi^{-1}(\bar{s})} w(s) r(s, a)$ and $\bar{P}(\bar{s}' \mid \bar{s}, a) = \sum_{s \in \phi^{-1}(\bar{s})} w(s) \sum_{s' \in \phi^{-1}(\bar{s}')} P(s' \mid s, a)$.

Following Li, Walsh, and Littman (2006) and Abel, Hershkowitz, and Littman (2016), $\phi$ belongs to one of four nested exact abstraction classes when for all $s_1, s_2 \in S$ with $\phi(s_1) = \phi(s_2)$:

1. **Model-irrelevance ($\phi_{\mathrm{model}}$):** $r(s_1, a) = r(s_2, a)$ and $\sum_{s' \in \phi^{-1}(\bar{s}')} P(s' \mid s_1, a) = \sum_{s' \in \phi^{-1}(\bar{s}')} P(s' \mid s_2, a)$ for all $a \in A$ and $\bar{s}' \in \bar{S}$ (exact probabilistic bisimulation).
2. **$Q^*$-irrelevance ($\phi_{Q^*}$):** $Q^*(s_1, a) = Q^*(s_2, a)$ for all $a \in A$.
3. **$a^*$-irrelevance ($\phi_{a^*}$):** some action $a^* \in A$, the same for the whole fiber $\phi^{-1}(\phi(s_1))$, is optimal at every state of that fiber ($Q^*(s, a^*) = V^*(s)$ whenever $\phi(s) = \phi(s_1)$), and $V^*(s_1) = V^*(s_2)$.
4. **$\pi^*$-irrelevance ($\phi_{\pi^*}$):** some action $a^* \in A$, the same for the whole fiber $\phi^{-1}(\phi(s_1))$, is optimal at every state of that fiber (without requiring $V^*(s_1) = V^*(s_2)$).

These four predicates are four of the five types of the Li–Walsh–Littman hierarchy of exact state abstractions; the fifth, $Q^\pi$-irrelevance, is not stated here.

## Depends on

- [Optimal value equivalence and policy lifting under MDP homomorphisms](mdp-homomorphism-optimal-value-equivalence.md)
- [Optimal value of a discounted Markov decision process](../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Proof depends on

- [Optimal value equivalence and policy lifting under MDP homomorphisms](mdp-homomorphism-optimal-value-equivalence.md)
- [Optimal value of a discounted Markov decision process](../../../heuristic-search-and-planning/value-iteration/optimal-value.md)

## Sources

- L. Li, T. J. Walsh, and M. L. Littman, *Towards a unified theory of state abstraction for MDPs*, International Symposium on Artificial Intelligence and Mathematics (ISAIM), 2006, Section 2 (the MDP, p. 2), Definition 1 (pp. 3–4), Definition 3 (pp. 4–5) and Theorem 2 (p. 5). Read in the file of the symposium's proceedings site, <http://anytime.cs.umass.edu/aimath06/proceedings/P21.pdf>, with its own page numbers.
- D. Abel, D. E. Hershkowitz, and M. L. Littman, *Near optimal behavior via approximate state abstraction*, Proceedings of the 33rd International Conference on Machine Learning (ICML 2016), PMLR 48, 2915–2923, Section 2 (the MDP: finitely many states and actions, transition probabilities), Section 3.3 (the framework of Li, Walsh, and Littman) and Section 4, Definitions 1–6 (the abstract MDP, with the actions and the discount of the ground MDP, and its weights). <https://proceedings.mlr.press/v48/abel16.pdf>

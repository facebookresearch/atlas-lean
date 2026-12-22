# Value-error bounds for approximate model and Q*-irrelevance state abstractions

Under an approximate model-irrelevance or $Q^*$-irrelevance state abstraction of a finite discounted MDP with rewards in $[0, 1]$, lifting the optimal abstract policy incurs bounded value suboptimality controlled explicitly by the reward, transition, and $Q^*$-approximation errors and, in the model-irrelevance case, the number of states.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be an MDP with finitely many states $S$, finitely many actions $A$ (at least one), transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s' \in S$ for every state $s$ and action $a$, rewards $r : S \times A \to [0, 1]$ and discount factor $\gamma \in [0, 1)$, let $\phi : S \to \bar{S}$ be a surjective abstraction with fiber weights $w$ inducing the abstract MDP $\mathcal{M}_\phi$, which has the states $\bar{S}$, the same actions $A$ and the same discount $\gamma$, and let $\pi_\phi^*(s) = \bar{\pi}^*(\phi(s))$ denote the ground policy lifted from an optimal policy $\bar{\pi}^*$ of $\mathcal{M}_\phi$.

1. **Approximate model-irrelevance bound.** Suppose there is $\varepsilon \ge 0$ such that for all $s_1, s_2 \in S$ with $\phi(s_1) = \phi(s_2)$, all $a \in A$ and all $\bar{s}' \in \bar{S}$, $|r(s_1, a) - r(s_2, a)| \le \varepsilon$ and $\bigl|\sum_{s' \in \phi^{-1}(\bar{s}')} P(s' \mid s_1, a) - \sum_{s' \in \phi^{-1}(\bar{s}')} P(s' \mid s_2, a)\bigr| \le \varepsilon$. Then for every $s \in S$,

    $$
    V^*_{\mathcal{M}}(s) - V^{\pi_\phi^*}_{\mathcal{M}}(s) \le \frac{2\varepsilon + 2\gamma(|S| - 1)\varepsilon}{(1 - \gamma)^3}
    $$

    (Abel, Hershkowitz, and Littman, ICML 2016, Definition 13 and Lemma 2).

2. **Approximate $Q^*$-irrelevance bounds.** Suppose $|Q^*_{\mathcal{M}}(s_1, a) - Q^*_{\mathcal{M}}(s_2, a)| \le \varepsilon$ whenever $\phi(s_1) = \phi(s_2)$ for all $a \in A$. Acting greedily on the fiber-averaged $\bar{Q}(\phi(s), a) = \sum_{u \in \phi^{-1}(\phi(s))} w(u) Q^*_{\mathcal{M}}(u, a)$ satisfies $\|\bar{Q} \circ \phi - Q^*_{\mathcal{M}}\|_\infty \le \varepsilon$ and hence (Singh and Yee, 1994) $V^*_{\mathcal{M}}(s) - V^{\pi_{Q^*}}_{\mathcal{M}}(s) \le \frac{2\varepsilon}{1 - \gamma}$, whereas lifting an optimal policy $\pi^*_\phi$ of the induced abstract MDP $\mathcal{M}_\phi$ satisfies $V^*_{\mathcal{M}}(s) - V^{\pi^*_\phi}_{\mathcal{M}}(s) \le \frac{2\varepsilon}{(1 - \gamma)^2}$ (Abel, Hershkowitz, and Littman, ICML 2016, Theorem 1 and Lemma 1).

## Depends on

- [Li–Walsh–Littman hierarchy of exact MDP state abstractions](li-walsh-littman-state-abstraction-hierarchy.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)

## Proof depends on

- [Li–Walsh–Littman hierarchy of exact MDP state abstractions](li-walsh-littman-state-abstraction-hierarchy.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)

## Sources

- S. P. Singh and R. C. Yee, *An upper bound on the loss from approximate optimal-value functions*, Machine Learning 16(3) (1994), 227–233, Corollary 2 (p. 231), used in part 2. <https://doi.org/10.1023/A:1022693225949>
- D. Abel, D. E. Hershkowitz, and M. L. Littman, *Near optimal behavior via approximate state abstraction*, Proceedings of the 33rd International Conference on Machine Learning (ICML 2016), PMLR 48, 2915–2923: Section 2 (the MDP: finitely many states and actions, transition probabilities, rewards in $[0, 1]$); Section 4, Definitions 1–6 (the abstract MDP, with the actions and the discount of the ground MDP); Section 5, Definitions 7–8 (the lifted policy) and Theorem 1; for part 1, Section 5.2, Definition 13 and Lemma 2; for part 2, Section 5.1, Definition 12 and Lemma 1. <https://proceedings.mlr.press/v48/abel16.pdf>

# Value-error bounds for approximate model and Q*-irrelevance state abstractions

Under an approximate model-irrelevance or $Q^*$-irrelevance state abstraction of a finite discounted MDP, lifting the optimal abstract policy incurs bounded value suboptimality controlled explicitly by the reward, transition, and $Q^*$-approximation errors.

Let $\mathcal{M} = (S, A, P, r, \gamma)$ be a finite MDP with rewards $r : S \times A \to [0, R_{\max}]$ ($R_{\max} > 0$) and discount factor $\gamma \in [0, 1)$, let $\phi : S \to \bar{S}$ be a surjective abstraction with fiber weights $w$ inducing the abstract MDP $\mathcal{M}_\phi$, and let $\pi_\phi^*(s) = \bar{\pi}^*(\phi(s))$ denote the ground policy lifted from an optimal policy $\bar{\pi}^*$ of $\mathcal{M}_\phi$.

1. **Approximate model-irrelevance bound.** Suppose there exist $\varepsilon_R, \varepsilon_T \ge 0$ such that for all $s_1, s_2 \in S$ with $\phi(s_1) = \phi(s_2)$ and all $a \in A$, $|r(s_1, a) - r(s_2, a)| \le \varepsilon_R$ and $\sum_{\bar{s}' \in \bar{S}} |P(\phi^{-1}(\bar{s}') \mid s_1, a) - P(\phi^{-1}(\bar{s}') \mid s_2, a)| \le \varepsilon_T$. Then for every $s \in S$ and $a \in A$,

$$
|Q^*_{\mathcal{M}}(s, a) - Q^*_{\mathcal{M}_\phi}(\phi(s), a)| \le \frac{\varepsilon_R}{1 - \gamma} + \frac{\gamma R_{\max} \varepsilon_T}{(1 - \gamma)^2},
$$

and applying the Singh–Yee greedy-policy bound to $Q^*_{\mathcal{M}_\phi} \circ \phi$ yields

$$
V^*_{\mathcal{M}}(s) - V^{\pi_\phi^*}_{\mathcal{M}}(s) \le \frac{2\varepsilon_R}{(1 - \gamma)^2} + \frac{2\gamma R_{\max} \varepsilon_T}{(1 - \gamma)^3}.
$$

(Under the per-cluster transition tolerance of Abel, Hershkowitz, and Littman, ICML 2016, Lemma 2, $|P(\phi^{-1}(\bar{s}') \mid s_1, a) - P(\phi^{-1}(\bar{s}') \mid s_2, a)| \le \varepsilon$ for each cluster $\bar{s}'$ with $r \in [0, 1]$, the $\ell_1$ sum satisfies $\varepsilon_T \le |\bar{S}|\varepsilon$ and Abel et al.'s Lemma 2 gives $(2\varepsilon + 2\gamma(|S| - 1)\varepsilon) / (1 - \gamma)^3$.)

2. **Approximate $Q^*$-irrelevance bounds.** Suppose $|Q^*_{\mathcal{M}}(s_1, a) - Q^*_{\mathcal{M}}(s_2, a)| \le \varepsilon$ whenever $\phi(s_1) = \phi(s_2)$ for all $a \in A$. Acting greedily on the fiber-averaged $\bar{Q}(\phi(s), a) = \sum_{u \in \phi^{-1}(\phi(s))} w(u) Q^*_{\mathcal{M}}(u, a)$ satisfies $\|\bar{Q} \circ \phi - Q^*_{\mathcal{M}}\|_\infty \le \varepsilon$ and hence (Singh and Yee, 1994) $V^*_{\mathcal{M}}(s) - V^{\pi_{Q^*}}_{\mathcal{M}}(s) \le \frac{2\varepsilon}{1 - \gamma}$, whereas lifting an optimal policy $\pi^*_\phi$ of the induced abstract MDP $\mathcal{M}_\phi$ satisfies $V^*_{\mathcal{M}}(s) - V^{\pi^*_\phi}_{\mathcal{M}}(s) \le \frac{2\varepsilon}{(1 - \gamma)^2}$ (Abel, Hershkowitz, and Littman, ICML 2016, Theorem 1 and Lemma 1).

## Depends on

- [Li–Walsh–Littman hierarchy of exact MDP state abstractions](li-walsh-littman-state-abstraction-hierarchy.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)

## Proof depends on

- [Li–Walsh–Littman hierarchy of exact MDP state abstractions](li-walsh-littman-state-abstraction-hierarchy.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)

## Sources

- S. P. Singh and R. C. Yee, *An upper bound on the loss from approximate optimal-value functions*, Machine Learning 16(3) (1994), 227–233, Corollary 2. <https://doi.org/10.1023/A:1022693225949>
- D. Abel, D. E. Hershkowitz, and M. L. Littman, *Near optimal behavior via approximate state abstraction*, Proceedings of the 33rd International Conference on Machine Learning (ICML 2016), PMLR 48, 2915–2923, Theorem 1 and Lemmas 1–2. <https://proceedings.mlr.press/v48/abel16.pdf>

# Infinite-horizon discounted belief Bellman operator and convexity of optimal value

For a finite discounted POMDP with $\gamma \in [0, 1)$, the belief-space Bellman operator is a $\gamma$-contraction on bounded functions on $\Delta(S)$ whose unique fixed point is convex, $\ell_1$-Lipschitz, and equal to the optimal history-policy value.

Let $(S, A, O, P, Z, r)$ be a finite POMDP with $|r(s, a)| \le R_{\max}$ and discount factor $\gamma \in [0, 1)$. On the Banach space $B(\Delta(S))$ of bounded functions $V : \Delta(S) \to \mathbb{R}$ equipped with the supremum norm $\|V\|_\infty = \sup_{b \in \Delta(S)} |V(b)|$, define the **belief Bellman optimality operator**

$$
(T_B V)(b) = \max_{a \in A} \left\{ \sum_{s \in S} b(s)\, r(s, a) + \gamma \sum_{\{o \in O : \Pr(o \mid b, a) > 0\}} \Pr(o \mid b, a)\, V\bigl(\tau(b, a, o)\bigr) \right\}.
$$

Then:

1. **Contraction and unique fixed point.** $T_B$ is monotone and a $\gamma$-contraction in $\|\cdot\|_\infty$: $\|T_B U - T_B V\|_\infty \le \gamma \|U - V\|_\infty$ for all $U, V \in B(\Delta(S))$, so it admits a unique fixed point $V^* \in B(\Delta(S))$ with $\|V^*\|_\infty \le R_{\max}/(1 - \gamma)$.
2. **Convexity and Lipschitz continuity.** $V^*$ is convex on $\Delta(S)$ and satisfies $|V^*(b) - V^*(b')| \le \frac{R_{\max}}{1 - \gamma} \|b - b'\|_1$ for all $b, b' \in \Delta(S)$.
3. **History-policy optimality.** For every initial belief $b_0 \in \Delta(S)$, $V^*(b_0)$ equals the supremum of expected discounted return $\mathbb{E}[\sum_{t=0}^\infty \gamma^t r(S_t, A_t)]$ over all history-dependent randomized policies.

## Depends on

- [The posterior belief state is a Markov sufficient statistic](belief-state-is-a-markov-sufficient-statistic.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)
- [Piecewise-linear convexity of finite-horizon POMDP values](../../../heuristic-search-and-planning/partially-observable-planning/piecewise-linear-convexity-of-finite-horizon-pomdp-values.md)

## Proof depends on

- [The posterior belief state is a Markov sufficient statistic](belief-state-is-a-markov-sufficient-statistic.md)
- [Bellman's operator is a contraction](../../../heuristic-search-and-planning/value-iteration/bellman-contracting.md)
- [Piecewise-linear convexity of finite-horizon POMDP values](../../../heuristic-search-and-planning/partially-observable-planning/piecewise-linear-convexity-of-finite-horizon-pomdp-values.md)

## Sources

- E. J. Sondik, *The optimal control of partially observable Markov processes over the infinite horizon: discounted costs*, Operations Research 26(2) (1978), 282–304, Section 2 (Theorems 1–2). <https://doi.org/10.1287/opre.26.2.282>

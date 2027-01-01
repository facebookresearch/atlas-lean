# Realizability, gap and leakage of leaking complete graph processes

Let $M_{a^\ast}$ be a [leaking complete graph process](leaking-complete-graph-processes.md) with the feature map $\phi$, and let $\theta^\ast = (1, v(a^\ast))$. Let $Q^\ast_h$ and $V^\ast_h$ be its optimal values at the stages $h = 1, \dots, H$, and $\Delta_h(s, a) = V^\ast_h(s) - Q^\ast_h(s, a)$.

1. For all $h$, $s$ and $a$ we have $Q^\ast_h(s, a) = \langle \phi(s, a), \theta^\ast \rangle$. Moreover $\lVert \theta^\ast \rVert_2 = \sqrt 2$ and $\lVert \phi(s, a) \rVert_2 \le 1$.
2. If $\Delta_h(s, a) > 0$, then $\Delta_h(s, a) \ge \frac1{24}$.
3. In the initial state, $V^\ast_1(1) = \frac13$, and $\Delta_1(1, a) \ge \frac5{24}$ for all $a \ne a^\ast$.
4. Under every policy, the probability of a state other than $f$ at the stage $h$ is at most $2^{-(h-1)}$.

## Depends on

- [Leaking complete graph processes](leaking-complete-graph-processes.md)
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md), for the policies in item 4

## Proof depends on

None.

## Expansion

A good expansion proves item 1 by backward induction on $h$, together with $V^\ast_h(i) = p(i, a^\ast)$ for $i \ne a^\ast$.

## Sources

- Y. Wang, R. Wang and S. M. Kakade, "An Exponential Lower Bound for Linearly Realizable MDP with Constant Suboptimality Gap", Advances in Neural Information Processing Systems 34 (NeurIPS 2021). Numbers from arXiv:2103.12690v2: Section 4.1, Lemma 2 (not read; unverified). <https://arxiv.org/abs/2103.12690v2>, for the realizability of a family of this kind. The proof is derived here.

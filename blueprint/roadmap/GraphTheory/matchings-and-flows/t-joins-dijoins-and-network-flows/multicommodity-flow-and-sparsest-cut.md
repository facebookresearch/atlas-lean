# Multicommodity flows and sparsest cuts

A multicommodity flow simultaneously routes multiple source–sink demand pairs inside shared undirected edge capacities, with its maximum concurrent throughput $\lambda^*$ bounded above by the sparsest cut ratio $\phi^*$ and the semimetric LP relaxation.

Let $G = (V, E)$ be a finite undirected graph with nonnegative edge capacities $c : E \to \mathbb{R}_{\ge 0}$, and let $\{(s_i, t_i, d_i)\}_{i=1}^k$ be $k \ge 1$ commodities with distinct terminals $s_i \ne t_i \in V$ and demands $d_i \ge 0$ (assuming $\sum_{i=1}^k d_i > 0$). Let $\mathcal{P}_i$ be the set of simple $s_i$–$t_i$ paths in $G$.

1. A **multicommodity flow of throughput $\lambda \ge 0$** assigns nonnegative path flows $f_i(P) \ge 0$ ($P \in \mathcal{P}_i$) such that

$$
\sum_{P \in \mathcal{P}_i} f_i(P) = \lambda d_i \; (i = 1, \dots, k), \qquad \sum_{i=1}^k \sum_{P \in \mathcal{P}_i,\; e \in P} f_i(P) \le c(e) \; (e \in E).
$$

The **maximum concurrent flow** value $\lambda^*$ is the supremum of all achievable $\lambda \ge 0$.

2. For a vertex subset $S \subseteq V$, let $\operatorname{dem}(S) = \sum_{i : |\{s_i, t_i\} \cap S| = 1} d_i$ be the total demand separated by $S$. The **sparsest cut ratio** is

$$
\phi^* = \min \left\{ \frac{c(\delta(S))}{\operatorname{dem}(S)} : S \subseteq V,\; \operatorname{dem}(S) > 0 \right\}.
$$

The **uniform sparsest cut** is the special case where every unordered pair $\{u, v\} \subseteq V$ has demand $d_{uv} = 1$, so $\operatorname{dem}(S) = |S|\,|V \setminus S|$.

3. Every cut $S$ with $\operatorname{dem}(S) > 0$ satisfies $\lambda^* \operatorname{dem}(S) \le c(\delta(S))$, hence weak duality $\lambda^* \le \phi^*$. The ratio $\phi^* / \lambda^*$ (when $\lambda^* > 0$) is the **flow–cut gap**.

## Depends on

- [Feasible flow](../max-flow-min-cut-theorem/is-feasible-flow.md)

## Proof depends on

None.

## Sources

- T. Leighton and S. Rao, "Multicommodity max-flow min-cut theorems and their use in designing approximation algorithms", *Journal of the ACM* 46(6) (1999), 787–832, §2, <https://doi.org/10.1145/331524.331526>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, Ch. 8 (§8.4–8.5) and Ch. 15 (§15.1), <https://doi.org/10.1017/CBO9780511921735>

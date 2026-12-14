# Robins–Zelikovsky 1.55-approximation for Steiner tree

Robins and Zelikovsky start from a minimum spanning tree on the terminals and greedily add full components chosen by their gain relative to their loss, the cost of reconnecting their Steiner points. This approximates Steiner tree within $1 + \tfrac{\ln 3}{2} \approx 1.55$, and within about $1.28$ in quasi-bipartite graphs.

**Theorem (Robins and Zelikovsky, 2005).** Let $G = (V, E)$ be a finite connected undirected graph with rational edge costs $c \colon E \to \mathbb{Q}_{\ge 0}$ and let $R \subseteq V$ be a set of terminals with $|R| \ge 2$. A *Steiner tree* is a subtree of $G$ containing every vertex of $R$, of cost $c(T) = \sum_{e \in T} c(e)$, and $\mathrm{OPT}$ is the minimum cost of a Steiner tree. For every fixed $\varepsilon > 0$ there is a deterministic polynomial-time algorithm (the loss-contracting algorithm of the source restricted to full components with a bounded number of terminals) that outputs a Steiner tree of cost at most

$$
\Big(1 + \frac{\ln 3}{2} + \varepsilon\Big)\,\mathrm{OPT},
$$

where $1 + \tfrac{\ln 3}{2} \approx 1.549$. If $G$ itself is *quasi-bipartite*, that is, no two vertices of $V \setminus R$ are adjacent in $G$, the same algorithm achieves ratio at most $1.28 + \varepsilon$; the same bound holds for instances given as complete graphs on $R$ with all edge costs in $\{1, 2\}$.

## Expansion

First contract every edge of cost $0$ (merging terminals where necessary); this changes neither the optimum nor the costs of corresponding trees, so we may assume all edge costs are positive, and we work in the metric completion. A *full component* is a Steiner tree for a subset of terminals in which all terminals are leaves; the *loss* of a full component $K$ is the minimum cost of a forest inside $K$ connecting each of its Steiner points to some terminal, and its *gain* is the decrease of the cost of the current terminal spanning tree when the terminals of $K$ are contracted, minus $c(K)$. With positive costs, a full component with a Steiner point has positive loss, and a full component without Steiner points is a single terminal–terminal edge whose gain is at most $0$ by the cycle property of minimum spanning trees. Starting from a minimum spanning tree of the terminals, the algorithm repeatedly chooses, among $k$-restricted full components with positive gain, one maximizing $\mathrm{gain}(K)/\mathrm{loss}(K)$ (a ratio of positive numbers), contracts $K$ with its loss, and stops when no component has positive gain. A potential argument on the remaining spanning-tree cost, compared with an optimal $k$-restricted Steiner tree, shows that the final cost is at most the connection cost of the optimum plus its loss times a logarithmic factor, and every Steiner tree has loss at most half its cost, which yields $1 + \tfrac{\ln 3}{2}$; the Borchers–Du theorem accounts for the $\varepsilon$ lost by restricting to $k$-restricted trees. For quasi-bipartite $G$ every full component of $G$ is a star with one Steiner centre, which gives the sharper bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Metric completion, contraction of zero-cost edges, and the minimum spanning tree on the terminals as a $2$-approximation.
- Full components, their gain with respect to a terminal spanning tree, and their loss.
- Loss lemma: every Steiner tree has total loss at most half its cost.
- Borchers–Du theorem on $k$-restricted Steiner trees.

## Depends on

- [Is Minimum Steiner Tree](../../metric-k-center-steiner-tree-and-tsp/is-minimum-steiner-tree.md)

## Proof depends on

- [Is Minimum Steiner Tree](../../metric-k-center-steiner-tree-and-tsp/is-minimum-steiner-tree.md)
- [The terminal MST is a 2-approximation for metric Steiner tree](../../metric-k-center-steiner-tree-and-tsp/metric-steiner-tree-mst-two-approximation.md)
- [The Kou-Markowsky-Berman heuristic for Steiner tree in graphs](../../metric-k-center-steiner-tree-and-tsp/kou-markowsky-berman-heuristic.md)

## Sources

- G. Robins and A. Zelikovsky, "Tighter bounds for graph Steiner tree approximation", SIAM Journal on Discrete Mathematics 19(1) (2005), 122–134, [https://doi.org/10.1137/s0895480101393155](https://doi.org/10.1137/s0895480101393155) (main theorems: ratio $1 + \frac{\ln 3}{2}$ in general graphs and about $1.28$ for quasi-bipartite graphs and complete graphs with edge costs $1$ and $2$, stated in Section 1; the loss-contracting algorithm and its analysis in the body).

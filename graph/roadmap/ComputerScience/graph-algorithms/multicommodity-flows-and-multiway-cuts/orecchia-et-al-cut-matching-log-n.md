# Orecchia–Schulman–Vazirani–Vishnoi O(log n) cut-matching game

Orecchia, Schulman, Vazirani and Vishnoi gave a cut-player strategy for the Khandekar–Rao–Vazirani cut-matching game that certifies edge expansion $\Omega(\log n)$ after $O(\log^2 n)$ rounds, giving an $O(\log n)$-approximation for edge expansion from polylogarithmically many single-commodity flows.

**Theorem (Orecchia, Schulman, Vazirani and Vishnoi, 2008).** In the cut-matching game on an even number $n \ge 2$ of vertices, in which each round the cut player picks a bisection and the matching player adds a perfect matching across it, there is a cut-player strategy, computable in time $\widetilde{O}(n)$ per round and based on heat-kernel random walks on the current union of matchings, such that against every matching player, after $T = O(\log^{2} n)$ rounds the union $H$ of the chosen matchings has edge expansion

$$
\min_{S \subseteq V,\ 0 < |S| \le n/2} \frac{|E_H(S, V \setminus S)|}{|S|} \ge c \log n
$$

for an absolute constant $c > 0$, with high probability. Consequently, there is a randomized algorithm that, for an undirected graph with $n$ vertices and $m$ edges, computes a set $S$ with $0 < |S| \le n/2$ whose edge expansion is at most $O(\log n)$ times the minimum edge expansion, using $O(\log^{2} n)$ single-commodity maximum-flow computations and total time $\widetilde{O}(m + n^{3/2})$.

## Expansion

The cut player computes the heat-kernel walk $\exp(-\eta L_t)$ on the current union of matchings, applied to a random vector, and splits the vertices at the median of the resulting projection, so that the bisection separates vertices whose walk distributions are far apart. The potential is the trace of the squared heat kernel, $\operatorname{tr}(\exp(-2\eta L_t))$, which starts at $n$; each matching across the chosen bisection decreases it by a constant fraction of its excess over the potential of an expander, as shown with the Golden–Thompson inequality. After $O(\log^2 n)$ rounds the potential certifies that the multicommodity flow embedding of an expander yields expansion $\Omega(\log n)$. The reduction to sparsest cut embeds $H$ into $G$ with congestion $O(\log^{2} n / \text{expansion})$ using the single-commodity flows, or exhibits a sparse cut.

The proof needs the game reduction, the heat-kernel potential argument, and the flow-embedding certificate.

Key unstated prerequisites needed before this node is ready for formalization:

- The Khandekar–Rao–Vazirani cut-matching game and its reduction from approximate sparsest cut to winning strategies.
- Multicommodity flow embeddings of a graph $H$ into $G$, and the bound of the expansion of $G$ by that of $H$ divided by the congestion.
- Single-commodity maximum flow and minimum cut, used by the matching player to route a bisection or find a sparse cut.
- Matrix exponential potentials and the Golden–Thompson inequality for bounding the heat-kernel trace decrease.

## Depends on

- [The Khandekar-Rao-Vazirani cut-matching game](../../../GraphTheory/graph-families-and-operations/expander-decomposition-and-pruning/krv-cut-matching-game.md)
- [Multicommodity flows and sparsest cuts](../../../GraphTheory/matchings-and-flows/t-joins-dijoins-and-network-flows/multicommodity-flow-and-sparsest-cut.md)

## Proof depends on

- [The Khandekar-Rao-Vazirani cut-matching game](../../../GraphTheory/graph-families-and-operations/expander-decomposition-and-pruning/krv-cut-matching-game.md)
- [Multicommodity flows and sparsest cuts](../../../GraphTheory/matchings-and-flows/t-joins-dijoins-and-network-flows/multicommodity-flow-and-sparsest-cut.md)
- [Edmonds-Karp computes a maximum flow and a minimum cut](../spanning-trees-flows-matchings/edmonds-karp-algorithm/edmonds-karp-max-flow-min-cut.md)

## Sources

- L. Orecchia, L. J. Schulman, U. V. Vazirani and N. K. Vishnoi, "On partitioning graphs via single commodity flows", Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008), 461–470, [https://doi.org/10.1145/1374376.1374442](https://doi.org/10.1145/1374376.1374442) (main results, as stated in the abstract and introduction).

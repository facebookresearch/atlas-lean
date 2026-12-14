# Klein–Ravi O(log k) node-weighted Steiner tree

Klein and Ravi approximate the node-weighted Steiner tree problem within $2 \ln k$, where $k$ is the number of terminals, by greedily contracting spiders that minimize cost per terminal merged. Since set cover reduces to the problem, a logarithmic ratio is best possible up to a constant factor.

**Theorem (Klein and Ravi, 1995).** Let $G = (V, E)$ be a finite connected undirected graph with vertex weights $w \colon V \to \mathbb{R}_{\ge 0}$ and a set $R \subseteq V$ of $k = |R| \ge 2$ terminals. A *node-weighted Steiner tree* is a connected subgraph $H$ of $G$ containing $R$, of weight $w(H) = \sum_{v \in V(H)} w(v)$, and $\mathrm{OPT}$ is the minimum weight of such a subgraph. There is a deterministic polynomial-time algorithm that outputs a connected subgraph containing $R$ of weight at most

$$
2 \ln k \cdot \mathrm{OPT}.
$$

## Expansion

Without loss of generality terminals have weight zero (their weight is paid by every solution). A *spider* is a tree with at most one vertex of degree greater than two, its centre, so that it consists of paths (legs) from the centre to its feet. The algorithm maintains a set of trees, initially the single terminals, and repeatedly finds a spider whose feet lie in at least two distinct current trees and which minimizes the ratio of its weight (excluding vertices already in the trees) to the number of trees it merges; such a spider is computed by node-weighted shortest paths from every candidate centre. It then merges the trees along the spider. The key *spider decomposition* lemma says that any node-weighted Steiner tree on $t$ current trees contains vertex-disjoint spiders covering all of them with total weight at most its weight, so some spider has weight at most $\mathrm{OPT}/t$ per tree it merges; since merging $j \ge 2$ trees decreases their number by $j - 1 \ge j/2$, the cost per unit decrease is at most $2\,\mathrm{OPT}/t$, and the usual greedy (set-cover style) harmonic summation over the shrinking number of trees then gives $2 \ln k$. The source also reduces set cover to node-weighted Steiner tree, preserving approximation ratios.

A formalization needs the spider decomposition lemma, the computation of a minimum-ratio spider, and the harmonic summation bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Spider decomposition: the vertices marked as terminals in a tree can be covered by vertex-disjoint spiders each containing at least two marked vertices, whose union is contained in the tree.
- Computing a spider of minimum weight-to-merged-trees ratio in polynomial time via node-weighted shortest paths from each centre.
- Greedy harmonic summation: if each step reduces the number $t$ of trees at cost at most $(2\,\mathrm{OPT}/t)$ per tree merged, the total cost is at most $2\,\mathrm{OPT}\,\ln k$.
- Approximation-preserving reduction from set cover to node-weighted Steiner tree, for the lower-bound remark.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Klein and R. Ravi, "A nearly best-possible approximation algorithm for node-weighted Steiner trees", Journal of Algorithms 19(1) (1995), 104–115, [https://doi.org/10.1006/jagm.1995.1029](https://doi.org/10.1006/jagm.1995.1029) (main result: a $2\ln k$-approximation for node-weighted Steiner tree, with the reduction from set cover).

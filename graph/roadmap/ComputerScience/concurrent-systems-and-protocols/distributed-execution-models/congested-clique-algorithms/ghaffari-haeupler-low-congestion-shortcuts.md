# Low-congestion shortcuts in planar networks and $\tilde O(D)$-round minimum spanning trees

Every partition of a planar network of diameter D into connected parts admits shortcut subgraphs with congestion and dilation O(D log D) for D ≥ 2, constructible in Õ(D) CONGEST rounds with high probability; with them a randomized algorithm computes a minimum spanning tree of a planar network in Õ(D) rounds.

**Theorem (Ghaffari and Haeupler, 2016).** Let $G = (V, E)$ be a graph and $S_1, \dots, S_N$ a partition of $V$ such that every induced subgraph $G[S_i]$ is connected. An *$\alpha$-congestion shortcut with dilation $\beta$* is a family of subgraphs $H_1, \dots, H_N \subseteq G$ such that (1) for each $i$ the diameter of $G[S_i] + H_i$ is at most $\beta$, and (2) every edge $e \in E$ lies in at most $\alpha$ of the subgraphs $G[S_i] + H_i$. Then:

1. there is a constant $C$ such that for every connected planar graph $G$ with $n \ge 2$ nodes and diameter $D$ and every such partition, there is an $\alpha$-congestion shortcut with dilation $\beta$ where $\max\{\alpha, \beta\} \le C \cdot D \log_2 \max\{D, 2\}$ (the logarithm is clipped at $2$ so that the bound is positive when $D = 1$), and such a shortcut can be computed by a randomized distributed algorithm in $\tilde O(D)$ rounds of the CONGEST model with high probability, in the representation in which every node knows, for each incident edge, the identifiers of the parts $i$ with that edge in $H_i$ (at most $\alpha$ of them);
2. consequently, for edge weights in $\{1, \dots, \mathrm{poly}(n)\}$, compared by the total order on triples (weight, smaller endpoint identifier, larger endpoint identifier), which makes all edges distinct and the minimum spanning tree unique, there is a randomized distributed algorithm that computes this minimum spanning tree of a weighted planar network in $\tilde O(D)$ rounds of the CONGEST model, with high probability.

Here $\tilde O$ hides factors polylogarithmic in $n$.

## Expansion

Part 2 follows from part 1 through a generic Borůvka-type method. In each of $O(\log n)$ phases the current MST fragments form a partition into connected parts; given an $\alpha$-congestion, $\beta$-dilation shortcut for this partition, all parts can simultaneously grow breadth-first-search trees inside $G[S_i] + H_i$ in $O(\alpha + \beta \log n)$ rounds using random delays, and then compute their minimum-weight outgoing edges by convergecast, which belong to the unique MST by the cut property because all comparisons use the same total order on edges; with equal weights and no consistent tie-breaking the chosen edges could close a cycle, which the total order excludes. Merging along these edges at least halves the number of fragments. With shortcuts of quality $K = \max\{\alpha, \beta\}$ this gives an MST in $O(\alpha \log n + \beta \log^2 n) = \tilde O(K)$ rounds with high probability, so $K = O(D \log D)$ gives $\tilde O(D)$. In general graphs the trivial shortcut, which gives every part with at least $\sqrt{n}$ nodes the whole graph, has quality $O(D + \sqrt{n})$ and recovers the $\tilde O(D + \sqrt{n})$ bound.

Part 1 is the planar-specific structural theorem of the source, whose proof uses the planar structure of the network to keep both the number of parts sharing an edge and the diameters of the shortcut parts at $O(D \log D)$; the source also gives a distributed construction of such shortcuts in $\tilde O(D)$ rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- The generic shortcut framework: simultaneous breadth-first searches and convergecasts in all parts with random delays, in $O(\alpha + \beta \log n)$ rounds with high probability.
- The cut property and the halving of the number of fragments in each Borůvka phase.
- The planar shortcut existence theorem with congestion and dilation $O(D \log D)$, including the structural use of planar embeddings.
- The distributed construction of the planar shortcuts in $\tilde O(D)$ rounds.

## Depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Minimum spanning trees via graphs on the whole vertex set](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md)

## Proof depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Minimum spanning trees via graphs on the whole vertex set](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md)
- [With distinct weights every MOE lies in every MST](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/moe-in-every-mst.md)
- [Component halving in Borůvka's algorithm](../../../graph-algorithms/spanning-trees-flows-matchings/boruvka-halving.md)

## Sources

- Mohsen Ghaffari and Bernhard Haeupler, "Distributed Algorithms for Planar Networks II: Low-Congestion Shortcuts, MST, and Min-Cut", *Proceedings of the Twenty-Seventh Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2016)*, 2016, 202–219, [https://doi.org/10.1137/1.9781611974331.ch16](https://doi.org/10.1137/1.9781611974331.ch16) (definition of shortcuts, the $O(D \log D)$ planar shortcut theorem with its $\tilde O(D)$-round construction, and the $\tilde O(D)$-round MST, stated in the abstract).
- Mohsen Ghaffari, *Improved Distributed Algorithms for Fundamental Graph Problems*, PhD thesis, Massachusetts Institute of Technology, 2017, [https://people.csail.mit.edu/ghaffari/papers/thesis.pdf](https://people.csail.mit.edu/ghaffari/papers/thesis.pdf) (Definition 6.1.1; Theorem 6.1.2 for the generic MST algorithm; Corollary 6.1.3; Theorem 6.1.4, quoting the previous source, for planar shortcuts; Corollary 6.1.5 for the planar MST; Claim 6.2.1).

# Räcke's theorem: $O(\log n)$-competitive oblivious routing in general undirected graphs

In every connected undirected network with positive capacities, there exists a static demand-independent (oblivious) routing scheme whose worst-case link congestion is at most $O(\log n)$ times the optimal demand-aware congestion for every possible traffic matrix simultaneously.

**Theorem (Räcke, 2008; building on Räcke, 2002).** Let $G = (V, E, c)$ be a connected undirected graph on $n$ vertices with positive edge capacities $c : E \to \mathbb{R}_{>0}$. Then there exists a polynomial-time computable oblivious routing scheme (a collection of unit $u$–$v$ flows $f_{u,v}$ for distinct $u, v \in V$, independent of the demand matrix; a demand $D(v, v)$ is served at $v$ and uses no edge) such that for every nonnegative demand matrix $D : V \times V \to \mathbb{R}_{\ge 0}$, the maximum edge congestion achieved by routing $D$ along these flows is at most

$$
O(\log n) \cdot \mathrm{OPT}_{\mathrm{cong}}(G, D),
$$

where $\mathrm{OPT}_{\mathrm{cong}}(G, D)$ is the minimum achievable congestion of any multicommodity flow routing $D$ in $G$. The proof constructs a convex combination of capacity-dominating routing trees with congestion distortion $O(\log n)$ (sharpening the first polylogarithmic existential $O(\log^3 n)$ bound of Räcke, 2002).

## Depends on

- [Multicommodity flows and sparsest cuts](../../../GraphTheory/matchings-and-flows/network-flows/t-joins-dijoins-and-network-flows/multicommodity-flow-and-sparsest-cut.md)

## Proof depends on

- [Fakcharoenphol-Rao-Talwar O(log n) expected-stretch tree embeddings](../../randomized-algorithms/sketching-streaming-and-similarity-hashing/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/frt-logarithmic-stretch-tree-embedding.md)

## Expansion

Formalize oblivious routing schemes, relative edge congestion, and routing-tree convex combinations. Follow Räcke's 2008 multiplicative-weights + FRT proof: frame the optimal convex combination of routing trees as a two-player zero-sum game between a tree-embedding player and an edge-weight adversary; given any edge-length vector $\ell$, apply [Fakcharoenphol-Rao-Talwar O(log n) expected-stretch tree embeddings](../../randomized-algorithms/sketching-streaming-and-similarity-hashing/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/frt-logarithmic-stretch-tree-embedding.md) to produce a routing tree $T$ with expected edge stretch $O(\log n)$ (so the dual edge-load bound holds on average); apply multiplicative weights update over $O(m \log m)$ iterations to extract a convex combination of trees achieving $O(\log n)$ congestion distortion for all demands simultaneously.

## Sources

- H. Räcke, "Optimal hierarchical decompositions for congestion minimization in networks", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008)*, 255–264.
- H. Räcke, "Minimizing congestion in general networks", *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002)*, 43–52.

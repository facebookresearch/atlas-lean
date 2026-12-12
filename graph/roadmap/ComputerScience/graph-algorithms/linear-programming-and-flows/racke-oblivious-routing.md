# Räcke's theorem: O(log n)-competitive oblivious routing in general undirected graphs

In any capacitated undirected network, there exists a static demand-independent (oblivious) routing scheme whose worst-case link congestion is at most $O(\log n)$ times the optimal demand-aware congestion for every possible traffic matrix simultaneously.

**Theorem (Räcke, 2002/2008).** Let $G = (V, E, c)$ be a connected undirected graph on $n$ vertices with positive edge capacities $c : E \to \mathbb{R}_{>0}$. Then there exists a polynomial-time computable oblivious routing scheme—a collection of unit $u$–$v$ flows $\{f_{u,v}\}_{u,v \in V}$ independent of the demand matrix—such that for every nonnegative demand matrix $D : V \times V \to \mathbb{R}_{\ge 0}$, the maximum edge congestion achieved by routing $D$ along $\{f_{u,v}\}$ is at most

$$
O(\log n) \cdot \mathrm{OPT}_{\mathrm{cong}}(G, D),
$$

where $\mathrm{OPT}_{\mathrm{cong}}(G, D)$ is the minimum achievable congestion of any multicommodity flow routing $D$ in $G$. Equivalently, $G$ admits a convex combination of capacity-dominating routing trees with congestion distortion $O(\log n)$.

## Depends on

- [Max-flow min-cut theorem for arc networks](../../../GraphTheory/matchings-and-flows/flows-on-arc-networks/arc-max-flow-min-cut.md)

## Proof depends on

- [Leighton–Rao multicommodity flow–cut gap theorem](../../../GraphTheory/matchings-and-flows/t-joins-dijoins-and-network-flows/leighton-rao-multicommodity-flow-cut-gap.md)

## Expansion

Formalize oblivious routing schemes, relative edge congestion, and routing-tree convex combinations (cut-based hierarchical decompositions). Follow Räcke's 2008 multiplicative-weights + FRT proof: frame the optimal convex combination of routing trees as a two-player zero-sum game between a tree-embedding player and an edge-weight adversary; given any edge-length vector $\ell$, use the Fakcharoenphol–Rao–Talwar probabilistic tree-embedding theorem to produce a routing tree $T$ with expected edge stretch $O(\log n)$ (so the dual edge-load bound holds on average); apply multiplicative weights update (Plotkin–Shmoys–Tardos) over $O(m \log m)$ iterations to extract a convex combination of trees achieving $O(\log n)$ congestion distortion for all demands simultaneously.

## Sources

- H. Räcke, "Minimizing congestion in general networks", *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002)*, 43–52.
- H. Räcke, "Optimal hierarchical decompositions for congestion minimization in networks", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC 2008)*, 255–264.

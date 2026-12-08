# Running time of general unordered tree alignment

This page concerns the alignment of two rooted trees whose children are unordered, as for fragmentation trees of compounds. The alignment may be global or local. It may score nodes, arcs or both, with similarities or with costs. The page asks how fast such an alignment can be computed, as a function of the tree sizes and maximum out-degrees.

Let $T_1 = (V_1, E_1)$ and $T_2 = (V_2, E_2)$ be rooted trees whose arcs are directed away from the root. The children of a node are unordered. An alignment is a tree whose nodes carry pairs from $(V_1 \cup \{-\}) \times (V_2 \cup \{-\})$, where $-$ is the gap symbol. In a **global** alignment, projecting onto either coordinate and contracting gap nodes recovers $T_1$ and $T_2$. In a **local** alignment, the same operation recovers an induced subtree of $T_1$ and of $T_2$.

Arc scoring uses a function $\sigma : (E_1 \cup \{-\}) \times (E_2 \cup \{-\}) \to \mathbb{R}$ on the arcs ending at each aligned node. It is summed over the non-root nodes of the alignment, and it is applied to the arc of $T_1$ and the arc of $T_2$ that end in the node's two coordinates, with $-$ when no such arc exists. Node scoring applies a function on pairs from $(V_1 \cup \{-\}) \times (V_2 \cup \{-\})$ to the labels of the alignment's nodes. The two scorings can be combined. With similarities, an optimal alignment maximizes the total score. With costs, it minimizes the total cost.

Let $n_i = |V_i|$, and let $d_i$ be the maximum out-degree of $T_i$. Let $\Delta = \max(d_1, d_2)$ and $\delta = \min(d_1, d_2)$.

**Theorem.** Without joins, any pairwise unordered tree alignment (global or local, scoring nodes, arcs or both, with similarities or costs) can be computed within the same bound as local alignment with joins, namely in time $O(3^{\Delta} \, 2^{\delta} \, \max(\delta, 1) \, n_1 n_2)$. The source prints the factor $\delta$. For $\delta \ge 1$ the two forms agree.

## Expansion

Unordered tree alignment is MAX SNP-hard in general, so some exponential dependence is expected. Here it is confined to the out-degree, which is small for fragmentation trees.

## Sources

- F. Hufsky, K. Dührkop, F. Rasche, M. Chimani, S. Böcker, "Fast alignment of fragmentation trees", Bioinformatics (2012), Section 3, Theorem 2. <https://doi.org/10.1093/bioinformatics/bts207> (PMC3371839)

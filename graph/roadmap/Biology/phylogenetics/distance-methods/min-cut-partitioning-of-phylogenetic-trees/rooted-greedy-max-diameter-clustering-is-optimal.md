# Rooted greedy max-diameter clustering is optimal

This page concerns a greedy post-order algorithm that cuts edges of a rooted, edge-weighted binary tree so that every cluster of leaves has diameter at most a threshold. It asks how many clusters the algorithm produces and how close the root stays to the leaves still connected to it.

Let $T = (V, E)$ be an unrooted binary tree with nonnegative edge weights $w$, leaf set $L$, and path length $d(u, v)$ between leaves. A partition $\{L_1, \dots, L_N\}$ of $L$ is **admissible** if it is the family of nonempty intersections of $L$ with the connected components of $(V, E \setminus C)$ for some cut set $C \subseteq E$. Its sets are the clusters. The **diameter** of a cluster $S \subseteq L$ is $\max_{u, v \in S} d(u, v)$, and $\alpha \ge 0$ is a threshold.

**Algorithm (max-diameter).** Root $T$ at a new node $o$ subdividing an arbitrary edge (its weight split into two nonnegative parts), so that every internal node has exactly two children. Write $T_o$ for this rooted tree. Set $B(v) = 0$ for every leaf. Visit internal nodes $u$ in post-order, with children $u_l, u_r$ and child-edge weights $w_l, w_r$:

- if $B(u_l) + w_l + B(u_r) + w_r > \alpha$, cut the child edge with the larger value of $B(\cdot) + w_\cdot$ and set $B(u)$ to the smaller of $B(u_l) + w_l$ and $B(u_r) + w_r$;
- otherwise set $B(u) = \max(B(u_l) + w_l, B(u_r) + w_r)$.

Return the leaf sets of the connected components. Here $B(u)$ is the distance from $u$ to the farthest leaf still connected to $u$ inside its subtree. So $B(o)$ is the distance from the root $o$ to the farthest leaf still connected to $o$ in a clustering of $T_o$.

**Theorem.** For the rooted tree $T_o$, the algorithm produces the minimum number of clusters of diameter at most $\alpha$; call a cut set of $T_o$ that attains this minimum *optimal*. The algorithm's cut set is one of the optimal cut sets that keep some leaf connected to the root $o$, and among these it minimizes $B(o)$, the distance from $o$ to the farthest leaf still connected to $o$ (a cut set that separates $o$ from every leaf has no such distance).

## Remarks

The source's claims beyond the statement above. The max-diameter problem with unit weights and the node-weighted sum problem were solved earlier in the theoretical computer science literature (Materials and methods: the linear-time solutions for the max-diameter and sum-length problems).

## Depends on

None.

## Proof depends on

The proof is in S1 Appendix of the source; dependencies not recorded.

## Sources

- M. Balaban, N. Moshiri, U. Mai, X. Jia, S. Mirarab, "TreeCluster: Clustering biological sequences using phylogenetic trees", PLoS ONE 14 (2019) e0221068, Abstract; Introduction; Materials and methods: Definitions 1–3, Algorithm 1; Linear-time solution for Max-diameter min-cut partitioning: Theorem 1, <https://doi.org/10.1371/journal.pone.0221068> (PMC6705769).

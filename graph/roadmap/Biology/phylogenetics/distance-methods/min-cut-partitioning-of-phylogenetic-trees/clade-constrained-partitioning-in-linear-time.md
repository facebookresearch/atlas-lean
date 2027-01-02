# Clade-constrained partitioning in linear time

This page concerns rooted phylogenetic trees on which every cluster of leaves must also be a clade. It asks how the greedy post-order algorithms for the max-diameter and sum-length min-cut partitioning problems change under this constraint, and what their running time then is.

Let $T_o$ be a rooted binary tree with root $o$, nonnegative edge weights $w$, leaf set $L$, and path length $d(u, v)$ between leaves. A **clade** is the set of all leaves that descend from one node. A partition $\{L_1, \dots, L_N\}$ of $L$ is **admissible** if it is the family of nonempty intersections of $L$ with the connected components of the tree after removing some cut set $C$ of edges. For a cluster-heterogeneity function $f_T$ and threshold $\alpha \ge 0$, the min-cut partitioning problem asks for an admissible partition with $f_T(L_i) \le \alpha$ for all $i$ and minimum $N$. It is the **max-diameter** problem when $f_T(S) = \max_{u, v \in S} d(u, v)$. It is the **sum-length** problem when $f_T(S)$ is the total branch length of the subtree spanned by $S$. Here *the problems* are these two problems with the added requirement that each $L_i$ is a clade.

**Greedy algorithms.** Set $B(v) = 0$ for every leaf. Visit internal nodes $u$ in post-order, with children $u_l, u_r$ and child-edge weights $w_l, w_r$. For max-diameter, $B(u)$ is the distance from $u$ to the farthest leaf still connected to $u$ inside its subtree. For sum-length, $B(u)$ is the total weight of descendant edges still connected to $u$. Without the clade constraint, if $B(u_l) + w_l + B(u_r) + w_r > \alpha$ the algorithms cut only the child edge with the larger $B(\cdot) + w_\cdot$. Otherwise they set $B(u)$ to $\max(B(u_l) + w_l, B(u_r) + w_r)$ for max-diameter, or to $B(u_l) + w_l + B(u_r) + w_r$ for sum-length.

## Depends on

None.

## Proof depends on

The source states this modification without a separate proof; dependencies not recorded.

## Expansion

A source check should state the rule by which the source's clade-constrained algorithms keep every cluster a clade, and their running time.

## Sources

- M. Balaban, N. Moshiri, U. Mai, X. Jia, S. Mirarab, "TreeCluster: Clustering biological sequences using phylogenetic trees", PLoS ONE 14 (2019) e0221068, Materials and methods: Definitions 1–3, Algorithm 1, paragraph on clade constraints for rooted trees, <https://doi.org/10.1371/journal.pone.0221068> (PMC6705769).

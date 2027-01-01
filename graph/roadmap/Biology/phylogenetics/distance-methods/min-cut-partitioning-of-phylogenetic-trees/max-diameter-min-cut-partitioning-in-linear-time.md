# Max-diameter min-cut partitioning in linear time

This page concerns the max-diameter min-cut partitioning problem on an unrooted, edge-weighted binary tree. The problem is to cut edges so that every cluster of leaves has diameter at most a threshold, with as few clusters as possible. The page asks what a greedy algorithm run on an arbitrary rooting of the tree achieves, and at what cost.

Let $T = (V, E)$ be an unrooted binary tree with nonnegative edge weights $w$, leaf set $L$, and path length $d(u, v)$ between leaves. A partition $\{L_1, \dots, L_N\}$ of $L$ is **admissible** if it is the family of nonempty intersections of $L$ with the connected components of $(V, E \setminus C)$ for some cut set $C \subseteq E$. For a cluster-heterogeneity function $f_T : 2^L \to \mathbb{R}$ and threshold $\alpha \ge 0$, the **min-cut partitioning problem** asks for an admissible partition with $f_T(L_i) \le \alpha$ for all $i$ and minimum $N$. The **max-diameter min-cut partitioning problem** is this problem with $f_T(S) = \max_{u, v \in S} d(u, v)$.

**Algorithm (max-diameter).** Root $T$ at a new node $o$ subdividing an arbitrary edge (its weight split into two nonnegative parts), so that every internal node has exactly two children. Write $T_o$ for this rooted tree. Set $B(v) = 0$ for every leaf. Visit internal nodes $u$ in post-order, with children $u_l, u_r$ and child-edge weights $w_l, w_r$:

- if $B(u_l) + w_l + B(u_r) + w_r > \alpha$, cut the child edge with the larger value of $B(\cdot) + w_\cdot$ and set $B(u)$ to the smaller of $B(u_l) + w_l$ and $B(u_r) + w_r$;
- otherwise set $B(u) = \max(B(u_l) + w_l, B(u_r) + w_r)$.

Return the leaf sets of the connected components. Here $B(u)$ is the distance from $u$ to the farthest leaf still connected to $u$ inside its subtree.

**Theorem.** Run the algorithm on $T_o$, with $o$ subdividing an arbitrary edge of $T$. Then the cut set obtained from an arbitrary rooting optimally solves the max-diameter min-cut partitioning problem on the unrooted tree. The running time is $O(|V|)$.

## Remarks

The source's claims beyond the statement above. For an ultrametric tree the clustering can proceed by cutting the tree at some distance from the root, but inferred phylogenetic trees are rarely ultrametric (Introduction). The source applies the algorithms to OTU clustering for microbiome data, HIV transmission clustering and divide-and-conquer multiple sequence alignment (Abstract).

## Depends on

None.

## Proof depends on

- [Rooted greedy max-diameter clustering is optimal](rooted-greedy-max-diameter-clustering-is-optimal.md)

## Sources

- M. Balaban, N. Moshiri, U. Mai, X. Jia, S. Mirarab, "TreeCluster: Clustering biological sequences using phylogenetic trees", PLoS ONE 14 (2019) e0221068, Abstract; Introduction; Materials and methods: Definitions 1–3, Algorithm 1; Linear-time solution for Max-diameter min-cut partitioning: Corollary 1, <https://doi.org/10.1371/journal.pone.0221068> (PMC6705769).

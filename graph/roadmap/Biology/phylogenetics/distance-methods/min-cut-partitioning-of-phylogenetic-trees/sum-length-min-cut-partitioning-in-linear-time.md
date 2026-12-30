# Sum-length min-cut partitioning in linear time

This page concerns the sum-length min-cut partitioning problem on an unrooted, edge-weighted binary tree. The problem is to cut edges so that the subtree spanned by each cluster of leaves has total branch length at most a threshold, with as few clusters as possible. The page asks what a greedy post-order algorithm achieves for it.

Let $T = (V, E)$ be an unrooted binary tree with nonnegative edge weights $w$ and leaf set $L$. A partition $\{L_1, \dots, L_N\}$ of $L$ is **admissible** if it is the family of nonempty intersections of $L$ with the connected components of $(V, E \setminus C)$ for some cut set $C \subseteq E$. For a cluster-heterogeneity function $f_T : 2^L \to \mathbb{R}$ and threshold $\alpha \ge 0$, the **min-cut partitioning problem** asks for an admissible partition with $f_T(L_i) \le \alpha$ for all $i$ and minimum $N$. The **sum-length problem** is this problem with $f_T(S) = \sum_{e \in \mathrm{edges}(T|_S)} w(e)$, the total branch length of the subtree spanned by $S$. Here $T|_S$ is the tree $T$ restricted to the leaves of $S$, and $\mathrm{edges}(T|_S)$ is its edge set.

**Algorithm (sum-length).** Root $T$ at a new node $o$ subdividing an arbitrary edge (its weight split into two nonnegative parts), so that every internal node has exactly two children. Here $B(u)$ is the total weight of descendant edges still connected to $u$. Set $B(v) = 0$ for every leaf. Visit internal nodes $u$ in post-order, with children $u_l, u_r$ and child-edge weights $w_l, w_r$:

- if $B(u_l) + w_l + B(u_r) + w_r > \alpha$, cut the child edge with the larger $B(\cdot) + w_\cdot$, so that $B(u)$ is the smaller of $B(u_l) + w_l$ and $B(u_r) + w_r$;
- otherwise set $B(u) = B(u_l) + w_l + B(u_r) + w_r$.

Return the leaf sets of the connected components.

**Theorem.** The algorithm above solves the sum-length problem optimally in linear time.

## Remarks

The source's claims beyond the statement above. The max-diameter problem with unit weights and the node-weighted sum problem were solved earlier in the theoretical computer science literature (Materials and methods: the linear-time solutions for the max-diameter and sum-length problems).

## Depends on

None.

## Proof depends on

The proof is in S1 Appendix of the source; dependencies not recorded.

## Sources

- M. Balaban, N. Moshiri, U. Mai, X. Jia, S. Mirarab, "TreeCluster: Clustering biological sequences using phylogenetic trees", PLoS ONE 14 (2019) e0221068, Abstract; Introduction; Materials and methods: Definitions 1–3, Algorithm 1; Linear solution for the Sum-length min-cut partitioning problem (Algorithm A and its proof in S1 Appendix), <https://doi.org/10.1371/journal.pone.0221068> (PMC6705769).

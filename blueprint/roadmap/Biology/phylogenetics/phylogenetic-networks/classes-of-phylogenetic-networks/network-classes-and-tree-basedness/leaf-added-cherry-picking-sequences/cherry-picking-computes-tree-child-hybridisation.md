# Cherry picking computes tree-child hybridisation

This page asks how the smallest hybridisation number of a tree-child network that displays a given finite set of rooted phylogenetic trees relates to cherry-picking sequences, which reduce all the trees at once by deleting leaves from cherries.

**Setting.** Let $\mathcal{P}$ be a finite set of rooted phylogenetic $X$-trees (not necessarily binary), $|X| \ge 2$. A rooted phylogenetic network $N$ on $X$ *displays* a phylogenetic $X$-tree $\mathcal T$ if, up to suppressing vertices with in-degree one and out-degree one, some binary refinement of $\mathcal T$ (a binary tree from which $\mathcal T$ is obtained by contracting internal edges) can be obtained from $N$ by deleting edges, leaves not in $X$ and any resulting vertices of out-degree zero; $N$ displays $\mathcal{P}$ if it displays every tree of $\mathcal P$; its hybridisation number is $h(N) = \sum_{v}(d^-(v) - 1)$ over vertices with in-degree $d^-(v) \ge 1$ other than the root. A *reticulation* is a vertex with in-degree at least two. Let $h_{\mathrm{tc}}(\mathcal{P})$ be the minimum of $h(N)$ over tree-child networks displaying $\mathcal{P}$ (every non-leaf vertex has a child that is not a reticulation).

*Cherry picking.* A *cherry* of a tree is a pair $\{x,y\}$ of leaves with a common parent. For an ordered pair $(x,y)$ of leaves, cherry picking $(x,y)$ in a tree $\mathcal{T}$ deletes $x$ (and suppresses its parent if needed) when $\{x,y\}$ is a cherry of $\mathcal{T}$, and leaves $\mathcal{T}$ unchanged otherwise. A sequence $\sigma = (x_1,y_1),\dots,(x_s,y_s),(x_{s+1},-)$ satisfying

$$x_i \notin \{y_{i+1},\dots,y_s\} \quad \text{for all } i \in \{1,\dots,s\}$$

is a **cherry-picking sequence** for $\mathcal{P}$ if picking the pairs in order, simultaneously in every tree, reduces every tree to the single vertex $x_{s+1}$. Its weight is $w(\sigma) = s + 1 - |X|$, and $s(\mathcal{P})$ is the minimum weight.

**Theorem.** For every finite set $\mathcal{P}$ of phylogenetic $X$-trees,

$$h_{\mathrm{tc}}(\mathcal{P}) = s(\mathcal{P}).$$

## Expansion

Reading a cherry-picking sequence backwards builds a network: the last element is the root leaf, and each pair $(x_i,y_i)$ either inserts $x_i$ as a sibling of $y_i$ (first occurrence of $x_i$ in the reversed order) or adds a reticulation edge from the pendant edge of $y_i$ into the existing pendant edge of $x_i$. The condition $x_i \notin \{y_{i+1},\dots,y_s\}$ (condition (P) in the source) guarantees the result is tree-child, every tree of $\mathcal{P}$ is displayed because each step undoes a cherry pick, and the resulting network has hybridisation number $h(N) \le s + 1 - |X| = w(\sigma)$ (Lemma 3.1); the weight bounds $h(N) = \sum_v (d^-(v) - 1)$, not the number of reticulation edges. Conversely, a tree-child network displaying $\mathcal{P}$ always has a cherry or reticulated cherry whose reduction yields such a sequence.

## Sources

- Simone Linz and Charles Semple, "Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies", arXiv:1712.04131 (2017), Theorem 2.1, <https://doi.org/10.48550/arXiv.1712.04131>. Published version: Advances in Applied Mathematics, 105:102-129, 2019, <https://doi.org/10.1016/j.aam.2019.01.004>.

# Leaf-added cherry picking computes hybridisation

This page asks how the smallest hybridisation number of an arbitrary rooted phylogenetic network that displays a given finite set of rooted phylogenetic trees can be read off cherry-picking sequences of the trees after auxiliary leaves are attached to them.

**Setting.** Let $\mathcal{P}$ be a finite set of rooted phylogenetic $X$-trees (not necessarily binary), $|X| \ge 2$. A rooted phylogenetic network $N$ on $X$ *displays* a phylogenetic $X$-tree $\mathcal T$ if, up to suppressing vertices with in-degree one and out-degree one, some binary refinement of $\mathcal T$ (a binary tree from which $\mathcal T$ is obtained by contracting internal edges) can be obtained from $N$ by deleting edges, leaves not in $X$ and any resulting vertices of out-degree zero; $N$ displays $\mathcal{P}$ if it displays every tree of $\mathcal P$; its hybridisation number is $h(N) = \sum_{v}(d^-(v) - 1)$ over vertices with in-degree $d^-(v) \ge 1$ other than the root. Let $h(\mathcal{P})$ be the minimum of $h(N)$ over all networks displaying $\mathcal{P}$.

*Cherry picking.* A *cherry* of a tree is a pair $\{x,y\}$ of leaves with a common parent. For an ordered pair $(x,y)$ of leaves, cherry picking $(x,y)$ in a tree $\mathcal{T}$ deletes $x$ (and suppresses its parent if needed) when $\{x,y\}$ is a cherry of $\mathcal{T}$, and leaves $\mathcal{T}$ unchanged otherwise. A sequence $\sigma = (x_1,y_1),\dots,(x_s,y_s),(x_{s+1},-)$ satisfying

$$x_i \notin \{y_{i+1},\dots,y_s\} \quad \text{for all } i \in \{1,\dots,s\}$$

is a **cherry-picking sequence** for a set of trees if picking the pairs in order, simultaneously in every tree, reduces every tree to the single vertex $x_{s+1}$. *Attaching* a new leaf $z$ to a tree means subdividing an edge and hanging $z$ there, adding $z$ above the root, or joining $z$ to an existing interior vertex. A **leaf-added cherry-picking sequence** for $\mathcal{P}$ is a cherry-picking sequence of some set obtained from $\mathcal{P}$ by attaching a set $Z$ of auxiliary leaves ($Z \cap X = \emptyset$) to each tree; its weight is $s + 1 - (|X| + |Z|)$, and $s_+(\mathcal{P})$ is the minimum weight.

**Theorem.** For every finite set $\mathcal{P}$ of phylogenetic $X$-trees,

$$h(\mathcal{P}) = s_+(\mathcal{P}).$$

## Expansion

For arbitrary networks the obstacle is that a reticulation may have no leaf "beneath" it to pick; attaching an auxiliary leaf below each problematic reticulation makes the network tree-child without changing its hybridisation number. For two binary trees $h(\mathcal{P})$ equals the size of a maximum acyclic agreement forest minus one, but no agreement-forest characterisation is known for three or more trees; the leaf-added sequences supply one for any number of (non-binary) trees.

## Sources

- Simone Linz and Charles Semple, "Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies", arXiv:1712.04131 (2017), Theorem 2.2, <https://doi.org/10.48550/arXiv.1712.04131>. Published version: Advances in Applied Mathematics, 105:102-129, 2019, <https://doi.org/10.1016/j.aam.2019.01.004>.

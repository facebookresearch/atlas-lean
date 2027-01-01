# Hybridisation number equals the minimum weight of a leaf-added cherry-picking sequence

**Setting.** Let $\mathcal{P}$ be a finite set of rooted phylogenetic $X$-trees (not necessarily binary), $|X| \ge 2$. A rooted phylogenetic network $N$ on $X$ *displays* a phylogenetic $X$-tree $\mathcal T$ if, up to suppressing vertices with in-degree one and out-degree one, some binary refinement of $\mathcal T$ (a binary tree from which $\mathcal T$ is obtained by contracting internal edges) can be obtained from $N$ by deleting edges, leaves not in $X$ and any resulting vertices of out-degree zero; $N$ displays $\mathcal{P}$ if it displays every tree of $\mathcal P$; its hybridisation number is $h(N) = \sum_{v}(d^-(v) - 1)$ over vertices with in-degree $d^-(v) \ge 1$ other than the root. Let $h(\mathcal{P})$ be the minimum of $h(N)$ over all networks displaying $\mathcal{P}$, and $h_{\mathrm{tc}}(\mathcal{P})$ the minimum over tree-child networks (every non-leaf vertex has a child that is not a reticulation).

*Cherry picking.* For an ordered pair $(x,y)$ of leaves, cherry picking $(x,y)$ in a tree $\mathcal{T}$ deletes $x$ (and suppresses its parent if needed) when $\{x,y\}$ is a cherry of $\mathcal{T}$, and leaves $\mathcal{T}$ unchanged otherwise. A sequence $\sigma = (x_1,y_1),\dots,(x_s,y_s),(x_{s+1},-)$ satisfying

$$x_i \notin \{y_{i+1},\dots,y_s\} \quad \text{for all } i \in \{1,\dots,s\}$$

is a **cherry-picking sequence** for $\mathcal{P}$ if picking the pairs in order, simultaneously in every tree, reduces every tree to the single vertex $x_{s+1}$. Its weight is $w(\sigma) = s + 1 - |X|$, and $s(\mathcal{P})$ is the minimum weight. *Attaching* a new leaf $z$ to a tree means subdividing an edge and hanging $z$ there, adding $z$ above the root, or joining $z$ to an existing interior vertex. A **leaf-added cherry-picking sequence** for $\mathcal{P}$ is a cherry-picking sequence of some set obtained from $\mathcal{P}$ by attaching a set $Z$ of auxiliary leaves ($Z \cap X = \emptyset$) to each tree; its weight is $s + 1 - (|X| + |Z|)$, and $s_+(\mathcal{P})$ is the minimum weight.

**Theorem.** For every nonempty finite set $\mathcal{P}$ of phylogenetic $X$-trees,

$$h(\mathcal{P}) = s_+(\mathcal{P}).$$

## Remarks

The source's claims beyond the statement above. Its other results on these trees are stated on pages of their own:

- [The tree-child hybridisation number is the least weight of a cherry-picking sequence](tree-child-hybridization-number-eq-cherr.md) (Theorem 2.1);
- [Few auxiliary leaves turn the hybridisation number into a tree-child one](exists-attach-leaves-hybridization-numbe.md) (Theorem 4.2);
- [Attaching leaves can lower the least weight of a cherry-picking sequence](leaf-added-cherry-picking-number-le-and.md) (§2, p. 11 and Figure 2);
- [Some tree-child network displays all binary phylogenetic trees](exists-tree-child-displays-all-binary.md) (Theorem 1.3) and [Every set of phylogenetic trees is displayed by a tree-child network](exists-tree-child-displays-tree.md) (Corollary 1.4);
- [MINIMUM TREE-CHILD HYBRIDISATION belongs to NP](minimum-tree-child-hybridization-mem-np.md) and [SAT reduces to MINIMUM TREE-CHILD HYBRIDISATION](sat-dec-poly-many-one-red-minimum-tree-c.md): for a positive integer bound the problem is NP-complete (Theorem 1.2).

## Sources

- Simone Linz and Charles Semple, "Attaching leaves and picking cherries to characterise the hybridisation number for a set of phylogenies", arXiv:1712.04131 (2017), Section 1 (definition of display via binary refinements), Theorems 1.2 and 1.3, Corollary 1.4, Theorems 2.1 and 2.2, Theorem 4.2, <https://doi.org/10.48550/arXiv.1712.04131>. Published version: Advances in Applied Mathematics, 105:102-129, 2019, <https://doi.org/10.1016/j.aam.2019.01.004>.

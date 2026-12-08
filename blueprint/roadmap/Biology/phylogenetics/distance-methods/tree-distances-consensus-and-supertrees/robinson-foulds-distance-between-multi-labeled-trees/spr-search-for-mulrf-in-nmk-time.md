# SPR search for MulRF in Θ(nmk) time

This page concerns local search for a species tree that is close, in Robinson–Foulds distance, to a profile of multi-copy gene trees. It asks how fast the best species tree within one subtree prune and regraft move of a given species tree can be found.

**Setting.** A *mul-tree* $\mathcal T = (T, \varphi)$ is an unrooted tree $T$, whose internal vertices have degree at least three, with a surjective labeling map $\varphi$ from its leaves onto a label set. It is *singly labeled* when $\varphi$ is a bijection. Let $\mathcal P = (\mathcal T_1, \dots, \mathcal T_k)$ be a profile of mul-trees (multi-copy gene trees) and $\mathcal S = (S, \phi)$ a singly labeled binary species tree whose label set contains those of the $\mathcal T_i$. The *extension* $\mathcal S^*$ of $\mathcal S$ relative to a mul-tree $\mathcal T = (T, \varphi)$ replaces every leaf $s$ whose label appears $c > 1$ times in $\mathcal T$ by an internal vertex joined to $c$ leaves labeled $\phi(s)$. Define $\mathrm{RF}(\mathcal T, \mathcal S) = \mathrm{RF}(\mathcal T, \mathcal S^*)$, using the [mul-tree Robinson–Foulds distance](np-completeness-of-the-robinson-foulds-distance-between-mul-trees.md). This is the minimum number of edge contractions and refinements that turn $\mathcal T$ into a mul-tree isomorphic to $\mathcal S^*$ restricted to the labels of $\mathcal T$. Also define $\mathrm{RF}(\mathcal P, \mathcal S) = \sum_{\mathcal T \in \mathcal P} \mathrm{RF}(\mathcal T, \mathcal S)$. The MulRF problem asks for a binary species tree minimizing $\mathrm{RF}(\mathcal P, \mathcal S)$.

A *subtree prune and regraft* (SPR) operation on an unrooted binary singly labeled tree cuts an edge, which prunes a subtree. It then regrafts that subtree by the cut edge to a new vertex that subdivides an edge of the rest of the tree. The *SPR neighborhood* of $\mathcal S$ is the set of trees obtained from $\mathcal S$ by one SPR operation. The SPR Search problem takes $\mathcal P$ and a binary species tree $\mathcal S$, and asks for a species tree in the SPR neighborhood of $\mathcal S$ that minimizes $\mathrm{RF}(\mathcal P, \cdot)$ over that neighborhood. Here $|S|$ and $|T|$ are the numbers of leaves of the species tree and of a gene tree, and $|\mathcal P|$ is the number of gene trees in the profile.

**Theorem.** Let $n = |S|$, $m = |T| + |S|$ for each input tree (all of similar size), and $k = |\mathcal P|$. A species tree minimizing $\mathrm{RF}(\mathcal P, \cdot)$ over the SPR neighborhood of $\mathcal S$ can be found in $\Theta(nmk)$ time.

## Depends on

- [NP-completeness of the Robinson–Foulds distance between mul-trees](np-completeness-of-the-robinson-foulds-distance-between-mul-trees.md)

## Proof depends on

- [Labeling invariance of mul-tree RF distance](labeling-invariance-of-mul-tree-rf-distance.md)

## Expansion

With $T$ the differentiated gene tree, $\mathrm{RF}(T, S) = |\mathcal L(T)| - |I(T)| + 2|F_S| - 2$. Here $F_S$ is the set of internal vertices of $T$ whose vertex function (computed from LCA mappings) is zero. Pruning one side of an edge $\{x, y\}$ of $S$ and regrafting it along all edges of the other side changes $F_S$ by local gains and losses. So after one $\Theta(m)$ initialization, each regraft is scored in constant time. $\Theta(n)$ edges and $k$ gene trees give $\Theta(nmk)$.

## Sources

- R. Chaudhary, J. G. Burleigh and D. Fernández-Baca, "Inferring species trees from incongruent multi-copy gene trees using the Robinson-Foulds distance", *Algorithms for Molecular Biology* 8 (2013) 28, Problem 2 (SPR Search) and Theorem 4. <https://doi.org/10.1186/1748-7188-8-28> (PMC3874668)

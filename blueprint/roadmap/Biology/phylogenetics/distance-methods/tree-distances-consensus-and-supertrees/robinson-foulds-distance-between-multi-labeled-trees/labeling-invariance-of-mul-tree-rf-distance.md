# Labeling invariance of mul-tree RF distance

This page concerns the Robinson–Foulds distance from a multi-copy gene tree to a singly labeled species tree. It asks whether the way that duplicate leaf copies are told apart changes this distance, and so how the distance from a profile of gene trees to a species tree can be computed.

**Setting.** A *mul-tree* $\mathcal T = (T, \varphi)$ on a label set $X$ is an unrooted tree $T$, whose internal vertices have degree at least three, with a surjective labeling map $\varphi$ from the leaves of $T$ onto $X$. It is *singly labeled* when $\varphi$ is a bijection. Two mul-trees have *matching label multiplicities* when each common label labels the same number of leaves in both. Let $\mathcal P = (\mathcal T_1, \dots, \mathcal T_k)$ be a profile of mul-trees (multi-copy gene trees) and $\mathcal S = (S, \phi)$ a singly labeled binary species tree whose label set contains those of the $\mathcal T_i$. The *extension* $\mathcal S^*$ of $\mathcal S$ relative to a mul-tree $\mathcal T = (T, \varphi)$ replaces every leaf $s$ whose label appears $c > 1$ times in $\mathcal T$ by an internal vertex joined to $c$ leaves labeled $\phi(s)$. Define $\mathrm{RF}(\mathcal T, \mathcal S) = \mathrm{RF}(\mathcal T, \mathcal S^*)$, using the [mul-tree Robinson–Foulds distance](np-completeness-of-the-robinson-foulds-distance-between-mul-trees.md). This is the minimum number of edge contractions and refinements that turn $\mathcal T$ into a mul-tree isomorphic to $\mathcal S^*$ restricted to the labels of $\mathcal T$. Also define $\mathrm{RF}(\mathcal P, \mathcal S) = \sum_{\mathcal T \in \mathcal P} \mathrm{RF}(\mathcal T, \mathcal S)$.

A *full differentiation* of a mul-tree $(T, \varphi)$ is a singly labeled tree $(T, \varphi')$. It has the same underlying tree and a bijective labeling $\varphi'$, so it gives distinct new labels to leaves that share a label. Let $(T, \varphi')$ and $(S, \phi')$ be full differentiations of mul-trees $(T, \varphi)$ and $(S, \phi)$ that have matching label multiplicities. They are *consistent* if $\varphi'(\varphi^{-1}(a)) = \phi'(\phi^{-1}(a))$ for each common label $a$, that is, both use the same set of new labels for the copies of $a$. For singly labeled trees, $\mathrm{RF}$ is the usual Robinson–Foulds distance, computed from the splits of their internal edges.

**Theorem.** For a mul-tree $\mathcal T$ and the extension $\mathcal S^*$ of a species tree, every pair of consistent full differentiations $(T_1, S_1)$ and $(T_2, S_2)$ of $\mathcal T$ and $\mathcal S^*$ satisfies $\mathrm{RF}(T_1, S_1) = \mathrm{RF}(T_2, S_2)$. Hence $\mathrm{RF}(\mathcal P, \mathcal S)$ is computed in polynomial time by differentiating copies arbitrarily (for instance $a \mapsto a_1, \dots, a_c$ in both trees).

## Depends on

- [NP-completeness of the Robinson–Foulds distance between mul-trees](np-completeness-of-the-robinson-foulds-distance-between-mul-trees.md)

## Proof depends on

None.

## Expansion

In $\mathcal S^*$ all copies of a label form a cherry-like star under one vertex. So splits of the differentiated gene tree either keep all copies of $a$ on one side (and are matched independently of the labeling) or separate them (and can never be matched). Permuting new labels therefore leaves the matched count unchanged.

## Sources

- R. Chaudhary, J. G. Burleigh and D. Fernández-Baca, "Inferring species trees from incongruent multi-copy gene trees using the Robinson-Foulds distance", *Algorithms for Molecular Biology* 8 (2013) 28, Theorem 3. <https://doi.org/10.1186/1748-7188-8-28> (PMC3874668)

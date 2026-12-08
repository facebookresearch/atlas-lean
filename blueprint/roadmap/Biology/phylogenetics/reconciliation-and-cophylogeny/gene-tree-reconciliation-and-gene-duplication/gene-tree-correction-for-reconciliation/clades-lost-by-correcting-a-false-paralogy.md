# Clades lost by correcting a false paralogy

This page is about a reconciled gene tree in which a pair of genes required to be orthologous is seen as paralogous. It asks which clades of the tree are lost by any tree that makes that pair orthologous, and how many clades are lost by any tree that satisfies all the orthology constraints.

**Setting.** Let $G$ be a rooted binary gene tree reconciled with a species tree $S$ by the LCA mapping $s(\cdot)$. Each leaf (extant gene) $g$ of $G$ belongs to a species $s(g)$, a leaf of $S$. Each node $g$ of $G$ gets $s(g) = \mathrm{lca}_S\{s(l) : l \text{ a leaf below } g\}$. Here $\mathrm{lca}_T(X)$ is the lowest common ancestor in a tree $T$ of a set $X$ of its nodes. An internal node $g$ with children $g_\ell, g_r$ is a speciation if $s(g) \ne s(g_\ell)$ and $s(g) \ne s(g_r)$, and a duplication otherwise. So each internal node is a speciation or a duplication. An ancestor of a node $x$ is a node on the path from the root to the parent of $x$. A node $y$ is a proper descendant of $x$ when $x$ is an ancestor of $y$. The clade of a node $x$ is the set of leaves that descend from $x$. Let $G'$ be a rooted binary tree on the leaves of $G$, reconciled with $S$ in the same way. $G'$ makes two leaves $a,b$ orthologous if $\mathrm{lca}_{G'}(a,b)$ is a speciation. $G'$ misses a clade of $G$ if that set of leaves is not a clade of $G'$. Let $P$ be a symmetric set (with $(g_1,g_2)$ it also contains $(g_2,g_1)$) of gene pairs $(g_1,g_2)$ of leaves of $G$ with $s(g_1) \ne s(g_2)$ that are required to be orthologous. A tree $G'$ satisfies $P$ if $\mathrm{lca}_{G'}(g_1,g_2)$ is a speciation for every pair. A pair in $P$ whose LCA in $G$ is a duplication is a false paralogous pair. $P_f$ is the set of these.

**Non-preservable clades.** For leaves $a,b$ with $s(a) \ne s(b)$ put $r_{a,b} = \mathrm{lca}_G(a,b)$ and $s_{a,b} = \mathrm{lca}_S(s(a),s(b))$. Let $h_{a,b}$ be the highest node (closest to the root) on the path from $a$ to $r_{a,b}$ with $s(h_{a,b})$ a proper descendant of $s_{a,b}$, that is, a descendant of $s_{a,b}$ other than $s_{a,b}$ itself. It exists, since $s(a)$ is a leaf below $s_{a,b}$ when $s(a) \ne s(b)$, and it is never $r_{a,b}$. Let $H_{a,b}$ be the set of proper ancestors of $h_{a,b}$ that are proper descendants of $r_{a,b}$, and $H = \bigcup_{(a,b)\in P_f} H_{a,b}$. $|H|$ is the number of nodes in $H$.

**Lemma.** If $(a,b)$ is false paralogous and $G'$ makes $a,b$ orthologous, then no clade of a node in $H_{a,b}$ is a clade of $G'$; hence every tree satisfying $P$ misses at least $|H|$ clades of $G$.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Expansion

For a false paralogous pair, a clade above $h_{a,b}$ maps to $s_{a,b}$ or an ancestor and excludes $b$, so in any tree containing it the LCA of $a$ and $b$ would have that clade on one side and $b$ on the other, forcing a duplication; this gives the lower bound.

## Sources

- M. Lafond, M. Semeria, K. M. Swenson, E. Tannier, N. El-Mabrouk, "Gene tree correction guided by orthology", BMC Bioinformatics 14(Suppl 15):S5 (2013), Lemma 1 and the remark after it (section The Gene Orthology Correction Problem), <https://doi.org/10.1186/1471-2105-14-S15-S5>, PMCID PMC3851885.

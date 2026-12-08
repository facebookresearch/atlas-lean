# Optimal RF distance in Gene Orthology Correction

This page is about correcting a reconciled gene tree so that given pairs of genes become orthologous, while the corrected tree stays as close as possible to the original tree in Robinson–Foulds distance. It answers how far an optimal correction is from the original tree.

**Setting.** Let $G$ be a rooted binary gene tree reconciled with a species tree $S$ by the LCA mapping $s(\cdot)$. Each leaf (extant gene) $g$ of $G$ belongs to a species $s(g)$, a leaf of $S$. Each node $g$ of $G$ gets $s(g) = \mathrm{lca}_S\{s(l) : l \text{ a leaf below } g\}$. Here $\mathrm{lca}_T(X)$ is the lowest common ancestor in a tree $T$ of a set $X$ of its nodes. An internal node $g$ with children $g_\ell, g_r$ is a speciation if $s(g) \ne s(g_\ell)$ and $s(g) \ne s(g_r)$, and a duplication otherwise. So each internal node is a speciation or a duplication. An ancestor of a node $x$ is a node on the path from the root to the parent of $x$. A node $y$ is a proper descendant of $x$ when $x$ is an ancestor of $y$. The clade of a node $x$ is the set of leaves that descend from $x$. For trees on the same leaves, $\mathrm{RF}(G,G') = 2c(G,G')$, where $c(G,G')$ is the number of clades of $G$ absent from $G'$. Let $P$ be a symmetric set (with $(g_1,g_2)$ it also contains $(g_2,g_1)$) of gene pairs $(g_1,g_2)$ of leaves of $G$ with $s(g_1) \ne s(g_2)$ that are required to be orthologous. A rooted binary tree $G'$ on the leaves of $G$, reconciled with $S$ in the same way, satisfies $P$ if $\mathrm{lca}_{G'}(g_1,g_2)$ is a speciation for every pair. A pair in $P$ whose LCA in $G$ is a duplication is a false paralogous pair. $P_f$ is the set of these.

**Gene Orthology Correction (GOC).** Find $G_P$ satisfying $P$ with $\mathrm{RF}(G,G_P)$ minimum. Such a $G_P$ is a solution of GOC.

**Non-preservable clades.** For leaves $a,b$ with $s(a) \ne s(b)$ put $r_{a,b} = \mathrm{lca}_G(a,b)$ and $s_{a,b} = \mathrm{lca}_S(s(a),s(b))$. Let $h_{a,b}$ be the highest node (closest to the root) on the path from $a$ to $r_{a,b}$ with $s(h_{a,b})$ a proper descendant of $s_{a,b}$, that is, a descendant of $s_{a,b}$ other than $s_{a,b}$ itself. It exists, since $s(a)$ is a leaf below $s_{a,b}$ when $s(a) \ne s(b)$, and it is never $r_{a,b}$. Let $H_{a,b}$ be the set of proper ancestors of $h_{a,b}$ that are proper descendants of $r_{a,b}$, and $H = \bigcup_{(a,b)\in P_f} H_{a,b}$. $|H|$ is the number of nodes in $H$.

*Remark.* The source says only that $s(h_{a,b})$ is a descendant of $s_{a,b}$. The word proper is needed: with a non-strict descendant, the theorem fails. For $S = (A,B)$, $G = ((a,b'),b)$ with $a$ in $A$ and $b, b'$ in $B$, and $P = \{(a,b),(b,a)\}$, the root of $G$ is a duplication, so $(a,b)$ is false paralogous. A non-strict descendant would give $h_{a,b} = (a,b')$ and $h_{b,a} = b$, hence $H = \emptyset$, while every tree satisfying $P$ must break the clade $\{a,b'\}$ (so $\mathrm{RF}(G,G_P) = 2 \ne 0$). With proper descendants, $h_{a,b} = a$ and $H$ is the set holding the node $(a,b')$.

**Theorem.** Every solution of GOC satisfies $\mathrm{RF}(G,G_P) = 2|H|$.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)
- [Robinson–Foulds distance](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)
- [Robinson–Foulds distance](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)
- [Clades lost by correcting a false paralogy](clades-lost-by-correcting-a-false-paralogy.md)
- [Building an optimal GOC tree by regrafting](building-an-optimal-goc-tree-by-regrafting.md)

## Expansion

For a false paralogous pair, a clade above $h_{a,b}$ maps to $s_{a,b}$ or an ancestor and excludes $b$, so in any tree containing it the LCA of $a$ and $b$ would have that clade on one side and $b$ on the other, forcing a duplication; this gives the lower bound. The algorithm attains it: preservable nodes keep their clades because only whole preservable subtrees are moved, required orthologs end up in subtrees whose roots map to the two sides of $s_{g_1,g_2}$ (hence to unrelated species), and grafting each subtree just above its image in a copy of $S$ keeps the skeleton nodes as speciations, so the LCA of any two such subtrees is a speciation.

## Sources

- M. Lafond, M. Semeria, K. M. Swenson, E. Tannier, N. El-Mabrouk, "Gene tree correction guided by orthology", BMC Bioinformatics 14(Suppl 15):S5 (2013), Theorem 1, <https://doi.org/10.1186/1471-2105-14-S15-S5>, PMCID PMC3851885.

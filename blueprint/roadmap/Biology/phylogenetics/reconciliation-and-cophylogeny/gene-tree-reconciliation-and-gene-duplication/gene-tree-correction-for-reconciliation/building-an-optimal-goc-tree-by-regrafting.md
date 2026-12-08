# Building an optimal GOC tree by regrafting

This page is about building, for a reconciled gene tree and a set of gene pairs required to be orthologous, a corrected tree that satisfies these constraints and stays close to the original tree. It answers how such a tree is built from whole subtrees of the original tree, which clades it keeps, and how fast it is built.

**Setting.** Let $G$ be a rooted binary gene tree reconciled with a species tree $S$ by the LCA mapping $s(\cdot)$. Each leaf (extant gene) $g$ of $G$ belongs to a species $s(g)$, a leaf of $S$. Each node $g$ of $G$ gets $s(g) = \mathrm{lca}_S\{s(l) : l \text{ a leaf below } g\}$. Here $\mathrm{lca}_T(X)$ is the lowest common ancestor in a tree $T$ of a set $X$ of its nodes. An internal node $g$ with children $g_\ell, g_r$ is a speciation if $s(g) \ne s(g_\ell)$ and $s(g) \ne s(g_r)$, and a duplication otherwise. An ancestor of a node $x$ is a node on the path from the root to the parent of $x$. A node $y$ is a proper descendant of $x$ when $x$ is an ancestor of $y$. The clade of a node $x$ is the set of leaves that descend from $x$, and $V(G)$ is the set of nodes of $G$, with $|V(G)|$ its number of nodes. For trees on the same leaves, $\mathrm{RF}(G,G') = 2c(G,G')$, where $c(G,G')$ is the number of clades of $G$ absent from $G'$. Let $P$ be a symmetric set (with $(g_1,g_2)$ it also contains $(g_2,g_1)$) of gene pairs $(g_1,g_2)$ of leaves of $G$ with $s(g_1) \ne s(g_2)$ that are required to be orthologous, and let $|P|$ be its number of pairs. A rooted binary tree $G'$ on the leaves of $G$, reconciled with $S$ in the same way, satisfies $P$ if $\mathrm{lca}_{G'}(g_1,g_2)$ is a speciation for every pair. A pair in $P$ whose LCA in $G$ is a duplication is a false paralogous pair. $P_f$ is the set of these.

**Gene Orthology Correction (GOC).** Find $G_P$ satisfying $P$ with $\mathrm{RF}(G,G_P)$ minimum. Such a $G_P$ is a solution of GOC.

**Non-preservable clades.** For leaves $a,b$ with $s(a) \ne s(b)$ put $r_{a,b} = \mathrm{lca}_G(a,b)$ and $s_{a,b} = \mathrm{lca}_S(s(a),s(b))$. Let $h_{a,b}$ be the highest node (closest to the root) on the path from $a$ to $r_{a,b}$ with $s(h_{a,b})$ a proper descendant of $s_{a,b}$, that is, a descendant of $s_{a,b}$ other than $s_{a,b}$ itself. It exists, since $s(a)$ is a leaf below $s_{a,b}$ when $s(a) \ne s(b)$, and it is never $r_{a,b}$. Let $H_{a,b}$ be the set of proper ancestors of $h_{a,b}$ that are proper descendants of $r_{a,b}$, and $H = \bigcup_{(a,b)\in P_f} H_{a,b}$. The nodes of $V(G)\setminus H$ are the preservable nodes, and the clades of $V(G)\setminus H$ are the clades of these nodes. A tree preserves a clade of $G$ if that set of leaves is also one of its clades.

**Regrafting.** The highest preservable nodes below a node $x$ are the preservable proper descendants $y$ of $x$ such that no node strictly between $x$ and $y$ is preservable. Two nodes $x_1, x_2$ have unrelated species images if neither of $s(x_1), s(x_2)$ is equal to or an ancestor of the other in $S$. Regrafting a subtree with root $x$ onto a copy of $S$ means attaching $x$, through a new node, on the edge above the node $v$ of the copy with $s(v) = s(x)$ (or above $v$ under a new root when $v$ is the root). After all subtrees are grafted, the leaves of the copy are removed, nodes without gene leaves below them are removed, and nodes with one child are contracted. Regrafting is recursive: starting at the root of $G$, the subtrees rooted at the highest preservable nodes below it are regrafted onto a copy of $S$, and the same procedure is applied again inside each of these subtrees, with its root in place of the root of $G$, until the leaves are reached.

**Theorem.** For every instance of GOC, a solution preserving exactly the clades of $V(G)\setminus H$ is constructed in $O(|P|\cdot|V(G)|)$ time by recursively regrafting the subtrees rooted at the highest preservable nodes onto a copy of $S$, so that subtrees with unrelated species images are joined under speciation nodes.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)
- [Robinson–Foulds distance](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)
- [Robinson–Foulds distance](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)
- [Clades lost by correcting a false paralogy](clades-lost-by-correcting-a-false-paralogy.md)

## Expansion

The algorithm attains the lower bound: preservable nodes keep their clades because only whole preservable subtrees are moved, required orthologs end up in subtrees whose roots map to the two sides of $s_{g_1,g_2}$ (hence to unrelated species), and grafting each subtree just above its image in a copy of $S$ keeps the skeleton nodes as speciations, so the LCA of any two such subtrees is a speciation.

## Sources

- M. Lafond, M. Semeria, K. M. Swenson, E. Tannier, N. El-Mabrouk, "Gene tree correction guided by orthology", BMC Bioinformatics 14(Suppl 15):S5 (2013), section An algorithm for the GOC problem (Algorithm Outline, Lemmas 3–4) and section Maximum orthology tree (Algorithm 1, Lemmas 5–6, Corollary 1), <https://doi.org/10.1186/1471-2105-14-S15-S5>, PMCID PMC3851885.

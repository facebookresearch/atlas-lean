# Existence of a Clade Orthology Correction

This page is about correcting a reconciled gene tree so that chosen clades, which are now rooted at duplications, become rooted at speciations. It answers when such a corrected tree exists.

**Setting.** Let $G$ be a rooted binary gene tree reconciled with a species tree $S$ by the LCA mapping $s(\cdot)$. Each leaf (extant gene) $g$ of $G$ belongs to a species $s(g)$, a leaf of $S$. Each node $g$ of $G$ gets $s(g) = \mathrm{lca}_S\{s(l) : l \text{ a leaf below } g\}$. Here $\mathrm{lca}_T(X)$ is the lowest common ancestor in a tree $T$ of a set $X$ of its nodes. An internal node $g$ with children $g_\ell, g_r$ is a speciation if $s(g) \ne s(g_\ell)$ and $s(g) \ne s(g_r)$, and a duplication otherwise. The clade of a node $x$ is the set of leaves that descend from $x$. Let $C$ be a set of clades of $G$, each rooted at a duplication node of $G$. For $c \in C$, let $r(c) = \mathrm{lca}_G(c)$ be the root of $c$, and let $s(c) = s(r(c))$ be the species image of $c$. Two clades are leaf-disjoint if they share no leaf. A rooted binary gene tree $G'$ on the leaves of $G$, reconciled with $S$ by the LCA mapping, satisfies $C$ if every $c \in C$ is a clade of $G'$ and $\mathrm{lca}_{G'}(c)$ is a speciation. Such a $G'$ is a corrected tree.

*Remark.* The source defines satisfaction by the speciation condition alone. Its proof of necessity uses that $s(c)$ and the ancestry relation between the clades of $C$ stay unchanged in a corrected tree, which holds because each $c \in C$ stays a clade. Without that requirement the only-if part fails: for $S = (A,B)$, $a_1,a_2$ in $A$, $b_1,b_2$ in $B$, $G = (((a_1,b_1),a_2),b_2)$ and $C$ made of the duplication clades $\{a_1,b_1,a_2\}$ and $\{a_1,b_1,a_2,b_2\}$, the tree $((a_1,a_2),(b_1,b_2))$ has a speciation as the LCA of both sets, although the two clades overlap and have the same species image.

**Theorem.** (Clade Orthology Correction.) Given a set $C$ of clades of $G$, each rooted at a duplication node of $G$, that are required to be rooted at speciations, a corrected tree exists iff no clade $c \in C$ has $s(c)$ a leaf of $S$, and any two clades of $C$ are either leaf-disjoint or have different species images.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Sources

- M. Lafond, M. Semeria, K. M. Swenson, E. Tannier, N. El-Mabrouk, "Gene tree correction guided by orthology", BMC Bioinformatics 14(Suppl 15):S5 (2013), Theorem 2, <https://doi.org/10.1186/1471-2105-14-S15-S5>, PMCID PMC3851885.

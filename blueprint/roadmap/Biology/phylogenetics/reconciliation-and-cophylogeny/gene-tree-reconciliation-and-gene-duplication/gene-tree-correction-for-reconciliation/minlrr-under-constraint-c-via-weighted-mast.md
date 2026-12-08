# MINLRR under Constraint C via weighted MAST

This page concerns gene trees in which no apparent duplication lies above a non-apparent one. It asks how to choose the fewest gene leaves to remove so that every remaining duplication with respect to a given species tree is apparent, using agreement subtrees of a compressed weighted tree.

**Definitions.** A gene tree $T$ is a rooted binary tree whose leaves are genes labelled by their genomes (species) from a set $\mathcal G$, with repeated labels allowed; $L(x)$ denotes the genome set below a vertex $x$. A species tree $S$ on $\mathcal G$ is a rooted binary tree whose leaves are labelled by $\mathcal G$, each label on exactly one leaf. Given a species tree $S$ on $\mathcal G$, the LCA mapping sends $x$ to the lowest vertex $M(x)$ of $S$ with $L(x) \subseteq L(M(x))$, and $x$ is a duplication if $M(x)$ equals the image of one of its children. A vertex is an apparent duplication (AD) if its two child genome sets intersect; it is a duplication for every species tree. A duplication that is not an AD is a non-apparent duplication (NAD); it signals a species triplet $\{a,b,c\}$ that $x$ splits as $ab\,|\,c$ against the species tree. $T$ is MD-consistent with $S$ if all its duplications are apparent. A leaf removal deletes a leaf together with its parent and joins the remaining child to the parent's parent; a tree obtained from another by leaf removals is a subtree of it. A weighted tree is a uniquely leaf-labelled tree with leaf weights, and its value is the sum of its leaf weights; for a subtree $U$, the weighted tree induced by $(U,S)$ is $S$ restricted to $L(U)$ (the subtree of $S$ keeping exactly the leaves with labels in $L(U)$) with each leaf $s$ weighted by the number of leaves of $U$ labelled $s$. A vertex lies above another when it is its ancestor. A maximal subtree rooted at an AD vertex is the subtree below an AD vertex that has no AD ancestor; the leaves of $T$ outside these subtrees keep weight 1 in $T_I$ below. A weighted subtree of $T_I$ is a weighted tree obtained from $T_I$ by leaf removals, keeping the weights of the remaining leaves; it is consistent with $S$ when it is MD-consistent with $S$, which for a uniquely leaf-labelled tree means that it has no duplication.

**Problem.** MINLRR asks for the fewest gene leaves of $T$ to remove so that the result is MD-consistent with $S$.

**Theorem.** Suppose $T$ satisfies Constraint C: no AD vertex lies above a NAD vertex. Let $T_I$ be obtained by replacing each maximal subtree rooted at an AD vertex by its weighted induced tree. Then, if $W_{\max}$ is a maximum-value weighted agreement subtree of $T_I$ and $S$ (a weighted subtree of $T_I$ consistent with $S$ maximizing the total leaf weight), the subtree $T_{\max}$ of $T$ keeping exactly the leaves whose labels are in $W_{\max}$ solves MINLRR.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

None.

## Expansion

Removing leaves never turns a non-duplication into a duplication, and below an AD vertex the gene tree can be collapsed to the species tree on its genome set without creating NADs, which is why AD subtrees are replaced by weighted copies of $S$. Under Constraint C the remaining NADs lie in the uniquely labelled top part, where a vertex is a NAD exactly when it contradicts $S$ on some triplet, so removing labels until the top part agrees with $S$ is an agreement-subtree problem; the weights count how many gene leaves each label removal deletes. Conversely, any MD-consistent subtree of $T$ yields a weighted agreement subtree of the same value, giving optimality.

## Sources

- K. M. Swenson, A. Doroftei, N. El-Mabrouk, "Gene tree correction for reconciliation and species tree inference", Algorithms for Molecular Biology 7:31 (2012), Theorem 1, <https://doi.org/10.1186/1748-7188-7-31>, PMCID PMC3567949.

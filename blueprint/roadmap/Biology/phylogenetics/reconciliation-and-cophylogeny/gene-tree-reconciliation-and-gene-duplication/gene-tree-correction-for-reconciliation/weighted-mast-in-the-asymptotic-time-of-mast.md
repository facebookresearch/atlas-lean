# Weighted MAST in the asymptotic time of MAST

This page concerns the weighted maximum agreement subtree problem, where the leaves of a uniquely labelled tree carry weights and the agreement subtree with a species tree must have the largest total weight. It asks how its running time compares with that of the unweighted problem.

**Definitions.** A species tree $S$ on a set $\mathcal G$ of genomes is a rooted binary tree whose leaves are labelled by $\mathcal G$, each label on exactly one leaf. A weighted tree is a uniquely leaf-labelled rooted binary tree on $\mathcal G$ with positive integer leaf weights, and its value is the sum of its leaf weights. A leaf removal deletes a leaf together with its parent and joins the remaining child to the parent's parent; a tree obtained from another by leaf removals is a subtree of it, and its remaining leaves keep their weights. For a vertex $x$ with genome set $L(x)$, the LCA mapping sends $x$ to the lowest vertex $M(x)$ of $S$ with $L(x) \subseteq L(M(x))$, and $x$ is a duplication if $M(x)$ equals the image of one of its children. A uniquely leaf-labelled tree is consistent with $S$ when it has no duplication. A maximum agreement subtree of a uniquely leaf-labelled tree and $S$ is a subtree of it consistent with $S$ with the largest number of leaves; a weighted maximum agreement subtree of a weighted tree and $S$ is a subtree of it consistent with $S$ with the largest value. The usual maximum agreement subtree algorithms are the algorithms that compute a maximum agreement subtree of two binary trees, such as the $O(n^2)$ dynamic program of Steel and Warnow and the $O(n\log n)$ algorithm of Cole et al. on trees with $n$ leaves. The same asymptotic time means a running-time bound within a constant factor of that of the algorithm used.

**Lemma.** Weighted maximum agreement subtree is solved by the usual maximum agreement subtree algorithms in the same asymptotic time.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

None.

## Sources

- K. M. Swenson, A. Doroftei, N. El-Mabrouk, "Gene tree correction for reconciliation and species tree inference", Algorithms for Molecular Biology 7:31 (2012), proof of Theorem 2, <https://doi.org/10.1186/1748-7188-7-31>, PMCID PMC3567949.

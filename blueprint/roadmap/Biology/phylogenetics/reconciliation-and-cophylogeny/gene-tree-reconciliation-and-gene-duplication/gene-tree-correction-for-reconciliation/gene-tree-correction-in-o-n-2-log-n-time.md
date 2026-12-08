# Gene tree correction in O(n^2 log n) time

This page concerns the correction of general gene trees, where apparent and non-apparent duplications may alternate along a root-to-leaf path. It asks for the running time of the algorithm that repeatedly removes gene leaves through weighted agreement subtrees until only apparent duplications remain.

**Definitions.** A gene tree $T$ is a rooted binary tree whose leaves are genes labelled by their genomes (species) from a set $\mathcal G$, with repeated labels allowed; $L(x)$ denotes the genome set below a vertex $x$. A species tree $S$ on $\mathcal G$ is a rooted binary tree whose leaves are labelled by $\mathcal G$, each label on exactly one leaf. Given a species tree $S$ on $\mathcal G$, the LCA mapping sends $x$ to the lowest vertex $M(x)$ of $S$ with $L(x) \subseteq L(M(x))$, and $x$ is a duplication if $M(x)$ equals the image of one of its children. A vertex is an apparent duplication (AD) if its two child genome sets intersect; it is a duplication for every species tree. A duplication that is not an AD is a non-apparent duplication (NAD). $T$ is MD-consistent with $S$ if all its duplications are apparent. A leaf removal deletes a leaf together with its parent and joins the remaining child to the parent's parent; a tree obtained from another by leaf removals is a subtree of it. A weighted tree is a uniquely leaf-labelled tree with leaf weights, and its value is the sum of its leaf weights; for a subtree $U$, the weighted tree induced by $(U,S)$ is $S$ restricted to $L(U)$ (the subtree of $S$ keeping exactly the leaves with labels in $L(U)$) with each leaf $s$ weighted by the number of leaves of $U$ labelled $s$. A maximum-value weighted agreement subtree of a weighted tree and $S$ is a tree obtained from it by leaf removals that is MD-consistent with $S$ and has the largest value. General gene trees are gene trees not required to satisfy Constraint C (no AD vertex lies above a NAD vertex). The size $n$ of a tree is its number of leaves.

**Correction step.** If $T$ is MD-consistent with $S$, nothing is removed and the algorithm stops. Otherwise, $T_I$ is formed by replacing each maximal subtree of $T$ that is rooted at an AD vertex and contains no NAD vertex (the AD layer) by its weighted induced tree, every other leaf keeping weight 1. Then, for each maximal subtree of $T_I$ that contains no AD vertex (these are rooted at the NAD vertices nearest the AD layer), a maximum-value weighted agreement subtree of it and $S$ is computed, and the corresponding subtree of $T$ is replaced by its subtree keeping exactly the leaves whose labels are in that agreement subtree. The step is then applied again to the resulting tree.

**Theorem.** Let the correction step be as above. For general gene trees, iterating this step from the NAD vertices nearest the AD layer gives a correction algorithm running in $O(n^2\log n)$ time on a tree of size $n$.

## Depends on

- [Is LCAReconciliation](../lcareconciliation/is-lcareconciliation.md)

## Proof depends on

- [Weighted MAST in the asymptotic time of MAST](weighted-mast-in-the-asymptotic-time-of-mast.md)

## Sources

- K. M. Swenson, A. Doroftei, N. El-Mabrouk, "Gene tree correction for reconciliation and species tree inference", Algorithms for Molecular Biology 7:31 (2012), Theorem 2, <https://doi.org/10.1186/1748-7188-7-31>, PMCID PMC3567949.

# Leaf-number recursion for perfect phylogenies

This page counts rooted binary perfect phylogenies by sample size and number of leaves. It asks how each count can be computed from the counts for smaller sample sizes and fewer leaves, by splitting a tree at its root.

**Setting.** A rooted binary perfect phylogeny with sample size $s$ and $n$ leaves is a rooted binary unlabeled tree with $n$ leaves whose leaves carry positive integers summing to $s \ge n$, up to swapping sibling subtrees. For integers $s \ge n \ge 1$, let $b_{s,n}$ count them. In the recursion below, $j$ and $i$ are the number of leaves and the sample size of one of the two subtrees at the root, and the other subtree has $n-j$ leaves and sample size $s-i$. The factor $\mathbf{1}\{s,n \text{ both even}\}$ is $1$ when $s$ and $n$ are both even and $0$ otherwise.

**Proposition.** For every integer $s \ge 1$, $b_{s,1} = 1$, and for $s \ge n \ge 2$

$$b_{s,n} = \sum_{j=1}^{n-1}\sum_{i=j}^{s-n+j} \tfrac12\, b_{s-i,n-j}\, b_{i,j} + \tfrac12\, b_{s/2,n/2}\,\mathbf{1}\{s,n \text{ both even}\}.$$

## Expansion

The recursion comes from decomposing at the root and halving to correct for the unordered pair of root subtrees, with the diagonal term restoring the symmetric configurations counted once.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Proposition 6 (Section 4).

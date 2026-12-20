# Rooted non-plane tree

For two unlabelled rooted plane trees (general plane trees) $s,t$, define $s\approx t$ recursively on the vertex count of $s$. Write $s_1,\ldots,s_k$ and $t_1,\ldots,t_l$ for their respective lists of child subtrees. The defining condition is $k=l$ together with the existence of a permutation $\pi$ of $\{1,\ldots,k\}$ such that $s_i\approx t_{\pi(i)}$ for every $i$. For $k=l=0$ the empty permutation is allowed.

A rooted non-plane (or rooted unordered) tree is an equivalence class for $\approx$. Write $\mathcal H$ for the set of these classes, graded by the number of vertices in a representative.

## Depends on

- [Rooted plane tree](../../../../../Biology/bioinformatics/rna-secondary-structure/rna-branching-polytope-and-parametric-folding/plane-tree.md)
- [Size of a rooted tree](../../../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/euler-tour-tree/size.md)
- [Combinatorial class](../ordinary-symbolic-method/combinatorial-class.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.5.2, convention on the order of children in a rooted non-plane tree, p. 71](https://ac.cs.princeton.edu/home/AC.pdf).

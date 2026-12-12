# Cole-Farach-Colton-Hariharan-Przytycka-Thorup O(n log n) maximum agreement subtree

A maximum agreement subtree of two rooted binary phylogenetic trees with n leaves, the largest leaf set on which both trees induce the same topology, can be computed in O(n log n) time.

Let $T_1,T_2$ be rooted binary phylogenetic trees with the same leaf set $X$, $\lvert X\rvert=n$. A set $Y\subseteq X$ is an agreement set if the restrictions $T_1|_Y$ and $T_2|_Y$ are isomorphic as leaf-labelled trees; $\mathrm{MAST}(T_1,T_2)$ is the maximum size of an agreement set.

**Theorem (Cole–Farach-Colton–Hariharan–Przytycka–Thorup, 2000).** Under the hypotheses above, $\mathrm{MAST}(T_1,T_2)$ and a maximum agreement set can be computed in time

$$
O(n\log n).
$$

Correctness uses that $Y$ is an agreement set exactly when $T_1|_Y$ and $T_2|_Y$ display the same rooted triplets. The algorithm decomposes both trees into centroid paths and reduces the classical recursion over pairs of subtrees to maximum-weight bipartite matching subproblems; the $O(n\log n)$ bound comes from a specialized matching routine for the unbalanced instances that arise, together with an amortized analysis of their total size, as developed in the source. The method extends to trees of bounded degree with a degree-dependent bound.

## Depends on

None.

## Proof depends on

- [A rooted binary tree is determined by its triplets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/eq-of-displays-triplet-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Agreement subtrees and the MAST recursion over pairs of subtrees.
2. Centroid-path decomposition and reduction to weighted matching subproblems.
3. Amortized analysis giving O(n log n) for binary trees and the degree-dependent bound.

## Sources

- [R. Cole, M. Farach-Colton, R. Hariharan, T. Przytycka and M. Thorup, *An O(n log n) algorithm for the maximum agreement subtree problem for binary trees*, SIAM Journal on Computing (2000)](https://doi.org/10.1137/s0097539796313477)

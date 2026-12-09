# An NNI neighbour beats T on A_k(T) for k near n/2

This page asks whether a binary phylogenetic tree $T$ always scores at least as well as its NNI neighbours on its own alignment of characters that need exactly $k$ substitutions. The question concerns values of $k$ of the order of half the number of leaves.

**Setting.** Let $T$ be a binary phylogenetic $X$-tree with $|X| = n$. For a binary character $f : X \to \{a, b\}$, $l(f, T)$ is its parsimony score (minimum number of substitutions on $T$, computed by Fitch's algorithm), and for an alignment $A$, $l(A, T) = \sum_{f \in A} l(f, T)$. The $A_k$-alignment $A_k(T)$ consists of all binary characters $f$ with $l(f, T) = k$ (each character counted once, up to swapping $a$ and $b$). Two binary trees are NNI neighbours if one arises from the other by swapping two subtrees across an inner edge. A maximum parsimony tree for an alignment $A$ is a binary phylogenetic $X$-tree minimising $l(A, \cdot)$ among all binary phylogenetic $X$-trees. The notation $n \bmod 8$ denotes the remainder of $n$ on division by $8$.

**Theorem (failure for large $k$).** For every $n \ge 8$ there is a binary tree $T$ on $n$ leaves with an NNI neighbour $T'$ such that $l(A_k(T), T) > l(A_k(T), T')$, for

$$k = \tfrac{n-4}{2},\ \tfrac{n-3}{2},\ \tfrac{n-2}{2},\ \tfrac{n-1}{2},\ \tfrac{n}{2} \quad \text{according as } n \bmod 8 \equiv 0;\ \{1,7\};\ \{2,6\};\ \{3,5\};\ 4.$$

So $T$ need not be a maximum parsimony tree of its own $A_k$-alignment once $k$ is of order $n/2$.

## Proof sketch

An NNI move across the inner edge $e$ separating subtrees $T_1, T_2$ from $T_3, T_4$ changes a character's score only if the score on $e$ differs, by exactly one, between $T$ and $T'$. Compare the characters that favour $T$ with those that favour $T'$. Balanced choices of the four subtree sizes make the characters that favour $T'$ outnumber those that favour $T$ near $k \approx n/2$.

## Sources

- Mareike Fischer, "On the Correctness of Maximum Parsimony for Data with Few Substitutions in the NNI Neighborhood of Phylogenetic Trees", *Annals of Combinatorics* 29 (2025), 615–635, <https://doi.org/10.1007/s00026-024-00725-y>. Preprint version: arXiv:2403.01282 (2024), Theorem 4 and Table 1, <https://doi.org/10.48550/arXiv.2403.01282>.

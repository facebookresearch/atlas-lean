# Left inversion formula for realization numbers

This page rewrites the tree realization number of a strict barcode in terms of the permutation that sends the birth order of its finite bars to their death order. It asks which data of the barcode that number depends on.

**Setting.** A *merge tree* is a rooted tree with a height function. The height function is a function $h$ on its vertices that does not decrease from a child to its parent and takes the value $\infty$ at the root, so the sublevel-set components of the tree merge as the height increases. Its 0-dimensional persistence barcode records, by the elder rule, a bar $[b, d)$ for each branch, born at a leaf height $b$ and dying at the height $d$ where it merges into an older branch, plus one infinite bar $[b_0, \infty)$. A *strict* barcode $B = \{[b_0, \infty)\} \cup \{[b_i, d_i)\}_{i=1}^n$ has distinct endpoints, ordered by $b_0 < b_1 < \dots < b_n$. The *tree realization number* $R(B)$ is the number of isomorphism classes of merge trees (isomorphisms preserving heights) whose barcode is $B$.

Write $S_n$ for the symmetric group of all permutations of $\{1, \dots, n\}$. The *permutation type* $\sigma(B) \in S_n$ of $B$ maps birth order to death order. In other words, $\sigma(B)(i) = k$ when $d_i$ is the $k$-th smallest of the deaths $d_1, \dots, d_n$. Two strict barcodes with $n$ finite bars are *combinatorially equivalent* when they have the same permutation type. The *left inversion vector* of $\sigma \in S_n$ is $l_i(\sigma) = \#\{j \le i : \sigma(j) \ge \sigma(i)\}$, $i = 1, \dots, n$.

**Lemma.** For every strict barcode $B$ with $n$ finite bars, $R(B) = \prod_{i=1}^n l_i(\sigma(B))$, so $R$ depends only on the permutation type and is constant on combinatorial equivalence classes of barcodes.

## Expansion

When the barcode is built into a merge tree, each dying branch merges into an older branch alive at its death time. Sorting bars by birth, these candidates for bar $i$ are the earlier bars dying later, plus the infinite bar, which is the left inversion count.

## Sources

- Justin Curry, Jordan DeSha, Adélie Garin, Kathryn Hess, Lida Kanari and Brendan Mallery, "From trees to barcodes and back again II: Combinatorial and probabilistic aspects of a topological inverse problem", Computational Geometry 116 (2024), 102031, <https://doi.org/10.1016/j.comgeo.2023.102031>; numbering as in arXiv:2107.11212v2: Lemma 3.4.

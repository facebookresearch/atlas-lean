# Merge tree classes and maximal partition chains

This page counts merge trees with a fixed number of leaves up to combinatorial equivalence. It relates them to chains of set partitions, and it asks for the total of the realization numbers over all permutation types of a fixed size.

**Setting.** A *merge tree* is a rooted tree with a height function. The height function is a function $h$ on its vertices that does not decrease from a child to its parent and takes the value $\infty$ at the root, so the sublevel-set components of the tree merge as the height increases. A merge tree is *generic* when $h$ is injective. Two generic merge trees are *combinatorially equivalent* if some graph isomorphism between them preserves the order of the leaf (birth) heights and, separately, the order of the internal (death) heights.

The 0-dimensional persistence barcode of a merge tree records, by the elder rule, a bar $[b, d)$ for each branch, born at a leaf height $b$ and dying at the height $d$ where it merges into an older branch, plus one infinite bar $[b_0, \infty)$. A *strict* barcode $B = \{[b_0, \infty)\} \cup \{[b_i, d_i)\}_{i=1}^n$ has distinct endpoints, ordered by $b_0 < b_1 < \dots < b_n$. The *tree realization number* $R(B)$ is the number of isomorphism classes of merge trees (isomorphisms preserving heights) whose barcode is $B$.

Write $S_n$ for the symmetric group of all permutations of $\{1, \dots, n\}$. The *permutation type* $\sigma(B) \in S_n$ of $B$ maps birth order to death order. In other words, $\sigma(B)(i) = k$ when $d_i$ is the $k$-th smallest of the deaths $d_1, \dots, d_n$. The *left inversion vector* of $\sigma \in S_n$ is $l_i(\sigma) = \#\{j \le i : \sigma(j) \ge \sigma(i)\}$, $i = 1, \dots, n$. For $\sigma \in S_n$, write $R(\sigma) = \prod_{i=1}^n l_i(\sigma)$. This is the tree realization number $R(B)$ of every strict barcode $B$ of permutation type $\sigma$.

The *lattice of set partitions* of a finite set is the set of its partitions, ordered by refinement. A *maximal chain* in it is a totally ordered set of partitions that is not contained in a larger totally ordered set of partitions.

**Theorem.** Combinatorial equivalence classes of merge trees with $n+1$ leaves are in bijection with maximal chains in the lattice of set partitions of an $(n+1)$-element set; consequently

$$\sum_{\sigma \in S_n} R(\sigma) = \sum_{\sigma \in S_n} \prod_{i=1}^n l_i(\sigma) = \frac{(n+1)!\,n!}{2^n}.$$

## Sources

- Justin Curry, Jordan DeSha, Adélie Garin, Kathryn Hess, Lida Kanari and Brendan Mallery, "From trees to barcodes and back again II: Combinatorial and probabilistic aspects of a topological inverse problem", Computational Geometry 116 (2024), 102031, <https://doi.org/10.1016/j.comgeo.2023.102031>; numbering as in arXiv:2107.11212v2: Theorem 3.19.

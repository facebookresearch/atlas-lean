# Realization number counts combinatorial classes

This page asks how the realization number of a permutation relates to merge trees counted up to combinatorial equivalence. Under that equivalence, only adjacency and the separate height orders of the leaves and of the internal nodes matter.

**Setting.** A *merge tree* is a rooted tree with a height function. The height function is a function $h$ on its vertices that does not decrease from a child to its parent and takes the value $\infty$ at the root, so the sublevel-set components of the tree merge as the height increases. A merge tree is *generic* when $h$ is injective. Its 0-dimensional persistence barcode records, by the elder rule, a bar $[b, d)$ for each branch, born at a leaf height $b$ and dying at the height $d$ where it merges into an older branch, plus one infinite bar $[b_0, \infty)$. A *strict* barcode $B = \{[b_0, \infty)\} \cup \{[b_i, d_i)\}_{i=1}^n$ has distinct endpoints, ordered by $b_0 < b_1 < \dots < b_n$. The barcode of a generic merge tree is strict. The *tree realization number* $R(B)$ is the number of isomorphism classes of merge trees (isomorphisms preserving heights) whose barcode is $B$.

Write $S_n$ for the symmetric group of all permutations of $\{1, \dots, n\}$. The *permutation type* $\sigma(B) \in S_n$ of $B$ maps birth order to death order. In other words, $\sigma(B)(i) = k$ when $d_i$ is the $k$-th smallest of the deaths $d_1, \dots, d_n$. The *left inversion vector* of $\sigma \in S_n$ is $l_i(\sigma) = \#\{j \le i : \sigma(j) \ge \sigma(i)\}$, $i = 1, \dots, n$. For $\sigma \in S_n$, write $R(\sigma) = \prod_{i=1}^n l_i(\sigma)$. By the left inversion formula, this is the value of $R(B)$ for every strict barcode $B$ of permutation type $\sigma$.

Two generic merge trees are *combinatorially equivalent* if some graph isomorphism between them preserves the order of the leaf (birth) heights and, separately, the order of the internal (death) heights. A class is thus a combinatorial tree with a labelling of its leaves and a labelling of its internal nodes by height order, and it determines the permutation type of its barcode.

**Lemma.** For every $\sigma \in S_n$, $R(\sigma)$ is the number of combinatorial equivalence classes of merge trees whose barcode has permutation type $\sigma$.

## Expansion

These classes, not unlabelled tree shapes, are what $R$ counts. For $B = \{[0,\infty), [1,5), [2,4)\}$, $R(B) = 2$ since the bar $[2,4)$ may merge into either older branch at height $4$, yet both realizations have the same unlabelled rooted binary shape on three leaves. A barcode summarizes a tree, and $R(B)$ measures how many height-ordered (combinatorial) merge trees it cannot distinguish. Distinct such trees may share an unlabelled shape.

## Sources

- Justin Curry, Jordan DeSha, Adélie Garin, Kathryn Hess, Lida Kanari and Brendan Mallery, "From trees to barcodes and back again II: Combinatorial and probabilistic aspects of a topological inverse problem", Computational Geometry 116 (2024), 102031, <https://doi.org/10.1016/j.comgeo.2023.102031>; numbering as in arXiv:2107.11212v2: Lemma 3.17.

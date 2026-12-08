# Index formula for the tree realization number

This page asks how many merge trees, up to height-preserving isomorphism, have a given strict barcode. It expresses that count through the way the bars of the barcode are nested as intervals of the real line.

**Setting.** A *merge tree* is a rooted tree with a height function. The height function is a function $h$ on its vertices that does not decrease from a child to its parent and takes the value $\infty$ at the root, so the sublevel-set components of the tree merge as the height increases. Its 0-dimensional persistence barcode records, by the elder rule, a bar $[b, d)$ for each branch, born at a leaf height $b$ and dying at the height $d$ where it merges into an older branch, plus one infinite bar $[b_0, \infty)$. A *strict* barcode $B = \{[b_0, \infty)\} \cup \{[b_i, d_i)\}_{i=1}^n$ has distinct endpoints, ordered by $b_0 < b_1 < \dots < b_n$. Its $n$ finite bars are $I_j = [b_j, d_j)$ for $j = 1, \dots, n$. A bar *contains* $I_j$ when it contains $I_j$ as a subset of the real line. The *tree realization number* $R(B)$ is the number of isomorphism classes of merge trees (isomorphisms preserving heights) whose barcode is $B$.

**Theorem.** Let $B$ be a strict barcode with $n$ finite bars. Then $R(B) = \prod_{j=1}^n \mu(I_j)$, where the index $\mu(I_j)$ is the number of other bars of $B$, the infinite bar included, that contain $I_j = [b_j, d_j)$.

## Expansion

Building a merge tree from its barcode amounts to deciding, for each dying branch, which older branch alive at its death time it merges into. The candidates are exactly the bars containing it, which gives the product of indices. For $B = \{[0,\infty), [1,5), [2,4)\}$, $R(B) = 2$ since the bar $[2,4)$ may merge into either older branch at height $4$.

## Sources

- Justin Curry, Jordan DeSha, Adélie Garin, Kathryn Hess, Lida Kanari and Brendan Mallery, "From trees to barcodes and back again II: Combinatorial and probabilistic aspects of a topological inverse problem", Computational Geometry 116 (2024), 102031, <https://doi.org/10.1016/j.comgeo.2023.102031>; numbering as in arXiv:2107.11212v2: Proposition 2.20.

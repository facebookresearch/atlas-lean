# Vertices with a given number of children

For $k \in \mathbb{N}$ and a plane tree
$T$, the number of vertices of $T$, the root included, that have exactly $k$ children.
Recursively, the tree with child subtrees $T_1, \dots, T_m$ has
$[m = k] + \sum_i \operatorname{numVerticesWithChildren}(k, T_i)$ such vertices.

## Sources

- V. Hower, C. E. Heitsch, *Parametric analysis of RNA folding*, arXiv:0904.3700 (2009), Section 2.1 (the counts $d_k$).

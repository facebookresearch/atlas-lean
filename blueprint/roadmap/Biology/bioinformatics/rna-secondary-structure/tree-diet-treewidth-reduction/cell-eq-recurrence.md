# Recurrence for the table cells

Let `T` be a rooted tree of bags whose bags containing
each vertex are connected, let `G` be a graph on the vertex type, let `tw'` be a natural number,
let `i` be a node and let `f` be a coloring of the bag of `i` with at most `tw' + 1` green
vertices. Then the cell `c(Xᵢ, f)` equals the maximum, over the assignment maps `m` of the
orange vertices of `f`, of the sum over the children `j` of `i` of the maximum, over the
colorings `f'` of the bag of `j` compatible with `f` and `m`, of `c(Yⱼ, f')` plus the number of
edges in `count f f'`.

## Remarks

The source's claims beyond the statement above. Marchand, Ponty and Bulteau say "T is a
tree-decomposition of G if all edges of G are visible in T." (2022, Section 2, "Statement of
the problem(s) and results") and "We assume w.l.o.g that the tree-decomposition is rooted at an
empty bag R." (Section 4, "Decomposition of the search space and sub-problems", before
Theorem 6).

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, Theorem 6 and its proof.

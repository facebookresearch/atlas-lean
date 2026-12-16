# Separation lemma for realizable edges

Let `T` be a rooted tree of bags whose bags
containing each vertex are connected and whose root bag is empty, let `G` be a graph on the
vertex type, let `col` be a valid coloring of `T` and let `e` be an edge of `G` realizable under
`col`. Then there is exactly one node `j ≠ 0` such that `e` lies in
`count G (restrict col (parent j)) (restrict col j)`, and every node whose bag has both ends of
`e` green lies in the subtree of that `j`.

## Remarks

The source's claims beyond the statement above. Lemma 1 of Marchand, Ponty and Bulteau assumes a valid coloring of a
tree decomposition of $G$ rooted at an empty bag. In particular, every edge of $G$
has both ends in some bag.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, Lemma 1 and its proof.

# Every tree-diet is the green part of a valid coloring

Let `T` be a rooted tree of bags
whose bags containing each vertex are connected, and let `b` be a tree-diet of `T`. Then there is
a valid coloring `col` of `T` whose green part is `b`: `greenBag col i = b i` at every node `i`.

Marchand, Ponty and Bulteau state this for a `d`-tree-diet of a tree-decomposition of a graph
`G`, in the form of a valid coloring losing the same edges of `G`.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, proof of Proposition 1 (the coloring obtained from a tree-diet).

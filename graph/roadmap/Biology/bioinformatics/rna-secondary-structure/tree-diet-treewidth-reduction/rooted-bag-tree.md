# Rooted tree of bags

A finite rooted tree with nodes `0, …, n` and root `0`, given by a
parent map with `parent 0 = 0` (a Lean convention for the root) and `parent i < i` for every
node `i ≠ 0`, together with a finite bag `bag i` of vertices at every node.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results" (trees of bags) and section "FPT algorithm" (rooted tree-decompositions).

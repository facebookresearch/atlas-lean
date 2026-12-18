# Binary tree-decompositions

If every bag has at most `tw + 1` vertices and every node has
at most two children, the recurrence enumerates at most `24 * 12 ^ tw * (n + 1)` combinations,
an `O(12^{tw} n)` count.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, section "For general tree-decompositions" (the `O(12^{tw} n)` time on binary tree-decompositions) and Corollary 1.

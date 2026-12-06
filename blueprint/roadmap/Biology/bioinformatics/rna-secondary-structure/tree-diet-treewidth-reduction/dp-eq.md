# The algorithm evaluates the recurrence

For every node `i` and coloring `f`, `dp i f` is
`⊥` when `f` has more than `tw' + 1` green vertices, and otherwise equals the right-hand side of
the recurrence of Theorem 6 evaluated on the table `dp` itself.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, Theorems 6 and 7.

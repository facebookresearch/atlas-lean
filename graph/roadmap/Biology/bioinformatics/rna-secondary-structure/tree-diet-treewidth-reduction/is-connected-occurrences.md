# Connected occurrences

For every vertex `v`, any two nodes whose bags contain `v` are
joined to a common ancestor by upward paths along which every bag contains `v`: there are
`k, l ≤ n` (as elements of `Fin (n + 1)`) with `parent^[k] i = parent^[l] j`,
`v ∈ bag (parent^[m] i)` for all `m ≤ k` and `v ∈ bag (parent^[m] j)` for all `m ≤ l`: the
bags containing `v` are connected, a walk in the tree being written as two upward paths.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results".

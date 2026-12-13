# The dynamic program

`dp i f` is `⊥` when `f` has more than `tw' + 1` green vertices,
and otherwise the right-hand side of the recurrence with the values `dp j f'` at the children
`j` of `i`.

## Sources

- B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8, doi:10.1186/s13015-022-00213-z, Theorem 7 and its proof.

# The entropy change through the count-log-count sums

For annotation tuples `A` and `A'`
of length `N`, `|H(A) - H(A')| = |countLogCount A' - countLogCount A| / N`, where
`countLogCount A = ∑_z r_A(z) log r_A(z)`: as `log N` and `H(A)` are fixed, minimizing the
entropy change over the tuples `A'` amounts to optimizing `∑_z r_{A'}(z) log r_{A'}(z)`.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the expression of `ΔH(A, A')` before Equation (1)).

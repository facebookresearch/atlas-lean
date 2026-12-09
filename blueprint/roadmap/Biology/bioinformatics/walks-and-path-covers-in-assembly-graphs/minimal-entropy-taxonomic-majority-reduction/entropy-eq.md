# Closed form of the entropy of an annotation tuple

For every annotation tuple
`A : Fin N → X`, `H(A) = log N - (1 / N) ∑_z r_A(z) log r_A(z)`, the sum running over the taxa
that occur in `A`. For `N = 0` both sides are `0`.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the displayed expansion of `H(A)` before Equation (1)).

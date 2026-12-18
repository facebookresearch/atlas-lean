# Entropy of an annotation tuple

For `A : Fin N → X`, `entropy A` is the Shannon entropy
in nats of the empirical distribution `p_A(z) = r_A(z) / N` of its entries,
`H(A) = -∑_z p_A(z) log p_A(z)`, the sum running over the taxa that occur. It is CSLibExt's
`empiricalEntropy` of the positions grouped by `A`; for `N = 0` it is `0`.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1, Definition 2.

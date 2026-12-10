# Subtree entropy term

On a finite taxonomy, for a taxon `x` and an annotation tuple
`A'`, `deltaH x A' = δH(x; A') = -∑_{z ∈ X_x} r_{A'}(z) log r_{A'}(z)`, the sum over the subtree
`X_x` of the taxa `z` with `x ≤ z`; a taxon that does not occur contributes `0`.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (`δH(x; A, A')` before Equation (1)).

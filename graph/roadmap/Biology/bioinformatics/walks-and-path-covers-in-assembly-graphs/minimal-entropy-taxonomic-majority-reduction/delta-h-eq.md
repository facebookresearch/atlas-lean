# Tree recursion of the subtree entropy term

Let `X` be a finite taxonomy tree (the
ancestors of every taxon form a chain), `x` a taxon and `A'` an annotation tuple. Then
`δH(x; A') = -r_{A'}(x) log r_{A'}(x) + ∑_{y ∈ Y_x} δH(y; A')`, where `Y_x` is the set of
children of `x`, the taxa `y` covering `x` (`x ⋖ y`).

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1, Equation (1).

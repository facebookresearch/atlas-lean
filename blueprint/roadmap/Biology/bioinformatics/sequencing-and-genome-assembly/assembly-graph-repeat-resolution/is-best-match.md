# Best match of a gene

For genes `V` assigned to genomes by `genome : V → ι` and a
similarity score `s : V → V → α` valued in a linear order, where `s u w` scores gene `w`
against gene `u`, `IsBestMatch genome s u v` holds when `genome v ≠ genome u` and
`s u w ≤ s u v` for every gene `w` with `genome w = genome v`. Ties are not broken.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (symmetric best matches between genes in different genomes).

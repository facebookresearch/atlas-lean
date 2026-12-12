# Bound on the number of genes

For a finite type `V` of genes assigned to the genomes
of a finite type `ι` by `genome`, if each genome `i` has at most `p` genes, that is,
`(Finset.univ.filter fun v => genome v = i).card ≤ p`, then
`Fintype.card V ≤ Fintype.card ι * p`.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 ("n ≤ gp").

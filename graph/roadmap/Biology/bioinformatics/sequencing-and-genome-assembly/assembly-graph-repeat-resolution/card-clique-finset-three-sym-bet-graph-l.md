# Triangle bound for the symmetric best-hit graph

For a finite type `V` of genes assigned
to the genomes of a finite type `ι` by `genome` and a score `s` valued in a linear order, if
each genome `i` has at most `p` genes, that is,
`(Finset.univ.filter fun v => genome v = i).card ≤ p`, then `symBetGraph genome s` has at most
`(Fintype.card ι).choose 3 * p ^ 3` triangles (cliques with three vertices).

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (the number of triangles `t` satisfies `O(t) = O(g ^ 3)`).

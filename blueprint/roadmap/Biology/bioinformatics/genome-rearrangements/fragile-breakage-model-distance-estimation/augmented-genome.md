# Augmented genome in the mechanistic DCJ model

An augmented genome on the vertex set `V`
(gene extremities, telomeric vertices and fictional vertices) is a perfect matching of `V`, its
adjacencies. It is given by the map `partner` that sends each vertex to the vertex adjacent to it:
`partner (partner v) = v` and `partner v ≠ v` for every vertex `v`. Its adjacencies are the pairs
`{v, partner v}`.

## Sources

- P. Biller, L. Guéguen and E. Tannier, "Moments of genome evolution by Double Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, section "Genomes and DCJ".

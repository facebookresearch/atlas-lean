# k-Dollo completion of a binary mutation matrix

A k-completion `B` of `A` with no forbidden
`3 × 2` submatrix: for all maps `r : Fin 3 → ι` and `c : Fin 2 → μ`, the matrix
`(b_{r a, c b})` is not in `forbiddenPatterns k`. The maps range over every choice of three rows
and two columns in every order; the rows and columns of a forbidden submatrix are automatically
distinct (`injective_of_submatrix_mem_forbiddenPatterns`).

## Sources

- P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272, <https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Methods, section "Characterization of constrained k-Dollo phylogenies", Definition 3, which credits the definition to M. El-Kebir, *SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and error*, Bioinformatics 34 (2018) i671–i679, <https://doi.org/10.1093/bioinformatics/bty589>.

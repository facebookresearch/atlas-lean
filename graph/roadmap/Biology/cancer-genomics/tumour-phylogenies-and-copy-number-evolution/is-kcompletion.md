# k-completion of a binary mutation matrix

`B` has entries in `{0, …, k + 1}`, with
`b_{i,j} = 1 ↔ a_{i,j} = 1` and `b_{i,j} ∈ {0, 2, …, k + 1} ↔ a_{i,j} = 0`. A state `s ≥ 2` marks a
cell that carries the `(s - 1)`-th loss of the mutation.

## Sources

- P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272, <https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Methods, section "Characterization of constrained k-Dollo phylogenies", Definition 2, conditions (1) and (2); its condition (3), on germline mutations, lies outside this model of somatic mutations. The source credits the definition to M. El-Kebir, *SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and error*, Bioinformatics 34 (2018) i671–i679, <https://doi.org/10.1093/bioinformatics/bty589>.

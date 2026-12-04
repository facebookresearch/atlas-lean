# k-Dollo phylogeny matrix

The binary mutation matrix `A` has a k-Dollo phylogeny on some
finite node type: a rooted tree with an all-zero root whose leaves are labelled bijectively by the
rows of `A`, in which every mutation is gained on at most one edge and lost on at most `k`
edges.

## Sources

- P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272, <https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Results, section "Constrained k-Dollo model", the phylogeny matrix stated after Definition 1, with every cell in its own copy-number clone; the k-Dollo model of M. El-Kebir, *SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and error*, Bioinformatics 34 (2018) i671–i679, <https://doi.org/10.1093/bioinformatics/bty589>.

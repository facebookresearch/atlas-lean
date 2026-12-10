# k-Dollo phylogeny of a binary mutation matrix

On a finite node type `V`, a rooted tree
whose nodes carry labels `label v ∈ {0, 1}^μ` such that

* the root, the normal cell, has the all-zero label (every mutation is somatic);
* `leaf : ι → V` is injective and its image is exactly the set of leaves, so each leaf stands for
  one cell, and the leaf of cell `i` is labelled by the row `i` of `A`;
* for every mutation `j`, at most one edge `(parent v, v)` gains `j` (`label (parent v) j = 0` and
  `label v j = 1`), and at most `k` edges lose `j` (`label (parent v) j = 1` and `label v j = 0`).

For `k = 0` no mutation is lost: this is a rooted perfect phylogeny (infinite-sites model).

## Sources

- P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272, <https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Results, section "Constrained k-Dollo model": the k-Dollo model and Definition 1 (root label, at most one gain and at most `k` losses per mutation) with every cell in its own copy-number clone, which the source notes is the k-Dollo model, and the labelling of the `n` leaves by the rows of the matrix stated after Definition 1; the k-Dollo model of M. El-Kebir, *SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and error*, Bioinformatics 34 (2018) i671–i679, <https://doi.org/10.1093/bioinformatics/bty589>. That the root is never a leaf is a convention of this model.

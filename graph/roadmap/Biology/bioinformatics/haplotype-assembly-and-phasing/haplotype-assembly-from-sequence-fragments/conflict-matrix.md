# SNP–fragment matrix of a graph

For a graph `G` with linearly ordered vertices, the matrix
`conflictMatrix G` has a fragment for each vertex and an SNP for each edge. Fragment `v` covers
SNP `e` exactly when `v ∈ e`, and then reads allele `1` (`true`) when `v` is the larger endpoint
`Sym2.lift ⟨max, max_comm⟩ e` and allele `0` otherwise.

## Sources

- D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, proof of Lemma 1.

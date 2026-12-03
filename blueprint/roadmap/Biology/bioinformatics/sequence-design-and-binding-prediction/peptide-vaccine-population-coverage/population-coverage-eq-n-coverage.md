# Population Coverage eq n Coverage

The coverage is an instance of **maximum `n`-times coverage**
(`Cslib.Algorithms.Lean.MaxNTimesCoverage.nCoverage`, Liu, Dimitrakakis, Carter and Gifford, 2022):
its elements are the genotypes, with the weights `freq g.1 * freq g.2`, and its
overlays are the peptides, a peptide covering a genotype once for each allele the genotype carries
that displays it. A genotype's cover count is then its number of hits, and the objective is the
weight of the genotypes covered at least `n` times.

# Intron clusters and their quantification from split reads

In LeafCutter this applies to an overlapping intron group (optionally restricted to one strand), though the theorem itself requires neither genomic-interval overlap connectivity nor strand tagging (any site type with decidable equality suffices). `intron r` is the ordered donor–acceptor pair of a split-read alignment, and `hobserved` is the support condition stating that `s` contains exactly the distinct introns supported by reads meeting the minimum exon overhang on both sides. Finite alignment
sets and finitely many samples express the finite observed data needed for pooled sums and
terminating deletion rounds; the site type need not be finite. The input set `s` is then exactly
the set of introns with a positive pooled split-read count.

For every finite intron set, edges join distinct introns with equal donors or equal acceptors,
and an intron belongs to a component's label set exactly when it is in the input set and its
vertex maps to that connected component. Clusters are exactly the connected components
containing at least two vertices. In every round, pool counts over
samples, remove introns below either threshold against the cluster total before deletion,
rebuild the graph, and discard singleton components. Repeat until the intron set is unchanged:
this happens within `#s` rounds, and every later round leaves the final set unchanged.
The default thresholds are 30 reads and 1/1000 of the pooled cluster total, with equality kept.

For every final cluster and every sample, keep the original count vector and its sum.
Proportions are the counts divided by that sample's cluster total only when it is positive.
A zero-total sample keeps its all-zero count vector and has no proportion vector.

The source's own version uses split reads with at least 6 nt in each exon and thresholds of 30
reads and 0.1% (Li et al. 2018, Online Methods).

## Sources

- Y. I. Li et al., "Annotation-free quantification of RNA splicing using LeafCutter", Nature Genetics 50 (2018), 151–158, Figure 1 and Online Methods, "Identifying alternatively excised introns", https://doi.org/10.1038/s41588-017-0004-9.

The source groups overlapping introns before connecting those sharing splice sites; the general statement without overlap-connectivity or strand hypotheses (requiring only decidable equality on sites) is derived here.

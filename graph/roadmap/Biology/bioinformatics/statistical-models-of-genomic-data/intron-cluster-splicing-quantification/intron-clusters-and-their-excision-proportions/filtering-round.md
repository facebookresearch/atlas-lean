# Filtering round for intron clusters

Let $s$ be a finite set of introns, given as pairs of sites whose equality is decidable. Let $y_j \in \mathbb{N}$ be the number of reads of the intron $j$, pooled over the samples, and let $(m, f)$ be [filtering thresholds](filtering-thresholds.md). One *filtering round* turns $s$ into [a subset of $s$](../filter-round-subset.md) in two steps:

1. From each [cluster](intron-clusters-as-finite-sets.md) $C$ of $s$, it keeps the introns $j \in C$ with $y_j \ge m$ and $y_j \ge f \sum_{k \in C} y_k$. Every sum is taken before any intron is removed.
2. It forms the clusters of the set of all introns kept, and returns the introns of these clusters. So an intron that was kept but no longer shares a splice junction with another is removed too.

## Sources

- Y. I. Li, D. A. Knowles, J. Humphrey, A. N. Barbeira, S. P. Dickinson, H. K. Im and J. K. Pritchard, "Annotation-free quantification of RNA splicing using LeafCutter", *Nature Genetics* 50 (2018), 151–158, Figure 1 and Online Methods "Identifying alternatively excised introns", <https://doi.org/10.1038/s41588-017-0004-9> (PMC5742080).

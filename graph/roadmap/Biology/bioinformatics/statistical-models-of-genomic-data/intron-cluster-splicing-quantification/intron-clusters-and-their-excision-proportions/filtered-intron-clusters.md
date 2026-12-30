# Filtered intron clusters

Let $s$ be a finite set of introns, given as pairs of sites whose equality is decidable. For each sample $i$ of a finite set of samples and each intron $j$, let $y_{ij} \in \mathbb{N}$ be the number of reads of sample $i$ that support $j$. Given [filtering thresholds](filtering-thresholds.md), the *filtered intron clusters* of $s$ are the [clusters](intron-clusters-as-finite-sets.md) of the set that [iterated filtering](iterated-filtering.md) of $s$ with at most $|s|$ rounds returns, for the pooled counts $y_j = \sum_i y_{ij}$.

So the filtering is repeated until [no intron is removed](../filter-round-stabilises.md). It acts on the pooled counts, and a single sample can have no reads in a filtered cluster.

## Sources

- Y. I. Li, D. A. Knowles, J. Humphrey, A. N. Barbeira, S. P. Dickinson, H. K. Im and J. K. Pritchard, "Annotation-free quantification of RNA splicing using LeafCutter", *Nature Genetics* 50 (2018), 151–158, Figure 1 and Online Methods "Identifying alternatively excised introns", <https://doi.org/10.1038/s41588-017-0004-9> (PMC5742080).

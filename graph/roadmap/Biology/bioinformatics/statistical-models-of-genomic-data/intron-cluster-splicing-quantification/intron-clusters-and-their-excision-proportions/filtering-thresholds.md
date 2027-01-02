# Filtering thresholds for intron clusters

The *filtering thresholds* for [intron clusters](../intron-clusters-from-shared-splice-junctions.md) are a pair $(m, f)$ of

- a natural number $m$, the minimum number of reads of an intron, pooled over the samples;
- a nonnegative rational number $f$, the minimum share of an intron in the pooled reads of its cluster.

Both are inclusive: it is enough to attain them. The default values are $m = 30$ and $f = 1/1000$, which is $0.1\%$.

## Sources

- Y. I. Li, D. A. Knowles, J. Humphrey, A. N. Barbeira, S. P. Dickinson, H. K. Im and J. K. Pritchard, "Annotation-free quantification of RNA splicing using LeafCutter", *Nature Genetics* 50 (2018), 151–158, Figure 1 and Online Methods "Identifying alternatively excised introns", <https://doi.org/10.1038/s41588-017-0004-9> (PMC5742080).

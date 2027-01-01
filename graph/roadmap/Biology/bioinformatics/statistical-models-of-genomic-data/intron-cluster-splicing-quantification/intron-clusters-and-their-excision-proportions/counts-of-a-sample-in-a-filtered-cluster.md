# Counts of a sample in a filtered cluster

Let there be a finite set of samples, and let $y_{ij}$ be the number of reads of sample $i$ that support the intron $j$. Let $C$ be one of the [filtered intron clusters](filtered-intron-clusters.md) that a finite set of introns has for these numbers and some thresholds, where equality of sites is decidable. The *counts of sample $i$ in $C$* are the [intron counts](intron-counts-of-one-sample.md) $(y_{ij})_{j \in C}$, the original numbers of reads for the introns of $C$. They are kept even when all of them are $0$.

## Sources

- Y. I. Li, D. A. Knowles, J. Humphrey, A. N. Barbeira, S. P. Dickinson, H. K. Im and J. K. Pritchard, "Annotation-free quantification of RNA splicing using LeafCutter", *Nature Genetics* 50 (2018), 151–158, Figure 1 and Online Methods "Identifying alternatively excised introns", <https://doi.org/10.1038/s41588-017-0004-9> (PMC5742080).

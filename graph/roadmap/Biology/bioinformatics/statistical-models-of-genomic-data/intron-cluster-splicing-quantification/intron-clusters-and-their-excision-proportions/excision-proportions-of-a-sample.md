# Excision proportions of a sample

Let $(y_j)_{j \in C}$ be the [intron counts](intron-counts-of-one-sample.md) of one sample for the introns of a cluster $C$, and let $n = \sum_{j \in C} y_j$ be its [total count](total-count-of-a-sample-in-a-cluster.md) in $C$. If $n > 0$, the *excision proportions* of the sample in $C$ are the rational numbers

$$\frac{y_j}{n} \qquad (j \in C),$$

which [sum to $1$](../sum-proportions.md). If $n = 0$, the sample has no excision proportions in $C$, and no other values take their place. This is so [exactly when](../proportions-eq-none-iff.md) all its counts in $C$ are $0$.

The proportions are shares of the reads observed in the cluster. The definition takes any finite set $C$ of introns.

## Sources

- Y. I. Li, D. A. Knowles, J. Humphrey, A. N. Barbeira, S. P. Dickinson, H. K. Im and J. K. Pritchard, "Annotation-free quantification of RNA splicing using LeafCutter", *Nature Genetics* 50 (2018), 151–158, Figure 1 and Online Methods "Identifying alternatively excised introns", <https://doi.org/10.1038/s41588-017-0004-9> (PMC5742080).

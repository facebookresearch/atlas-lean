# Hartigan's consistency of single linkage for high-density clusters

Single linkage is consistent for high-density clusters in one dimension, but in higher dimensions only fractionally consistent because of chaining, while average and complete linkage are inconsistent.

**Theorem (Hartigan).** Let $f$ be a density on $\mathbb R^r$ and call the maximal connected subsets of $\{x:f(x)\ge c\}$, $c>0$, high-density clusters. A hierarchical clustering method applied to $n$ i.i.d. samples is consistent for high-density clusters if, for any two disjoint high-density clusters $A$ and $B$ of positive probability, the probability that the smallest sample cluster containing $A\cap\mathbb X_n$ is disjoint from the smallest sample cluster containing $B\cap\mathbb X_n$ tends to one; it is fractionally consistent if, with probability tending to one, there are disjoint sample clusters containing fixed positive fractions of $A\cap\mathbb X_n$ and of $B\cap\mathbb X_n$. Then:

1. for $r=1$ and $f$ continuous, single linkage is consistent for high-density clusters;
2. for $r\ge2$, single linkage is fractionally consistent for high-density clusters, under regularity assumptions on $f$ tied to continuum percolation, but in general not consistent: chaining through regions of lower density merges positive fractions of distinct clusters;
3. average linkage and complete linkage are not consistent for high-density clusters.

## Expansion

Define high-density clusters and the two consistency notions. In dimension one, show via spacings that between two clusters there is an interval of lower density in which the maximal sample gap exceeds the maximal gaps inside the clusters with probability tending to one. In higher dimensions, relate single-linkage clusters at a given threshold to connected components of unions of balls around sample points and invoke continuum percolation: above the critical intensity a giant component captures a positive fraction of each cluster, while chaining across lower-density regions prevents full consistency. Construct counterexamples for average and complete linkage.

## Depends on

- [Single-linkage ultrametric](../single-linkage-hierarchical-clustering/sl-dist.md)

## Proof depends on

- [Single-linkage ultrametric](../single-linkage-hierarchical-clustering/sl-dist.md)

## Sources

- J. A. Hartigan, *Consistency of single linkage for high-density clusters*, Journal of the American Statistical Association 76(374) (1981), main results. <https://doi.org/10.1080/01621459.1981.10477658>

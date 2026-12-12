# Bray-Curtis dissimilarity

For two communities described by abundance vectors $x, y \in \mathbb{R}^{S}$ over the same finite set of $S$ types, the Bray-Curtis dissimilarity is

$$\mathrm{BC}(x,y) = \frac{\sum_{i=1}^{S} |x_i - y_i|}{\sum_{i=1}^{S} (x_i + y_i)} .$$

It is meant for non-negative vectors with $\sum_i x_i + \sum_i y_i > 0$; the formula also accepts signed vectors, and it is read as $0$ when the denominator is $0$, including when both vectors are zero.

## Remarks

Its properties are stated on their own pages: it is [symmetric](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/bray-curtis-dissimilarity/bray-curtis-comm.md) and [zero from a vector to itself](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/bray-curtis-dissimilarity/bray-curtis-self.md); with positive combined total, it equals $1 - 2\sum_i \min(x_i,y_i) / \sum_i (x_i + y_i)$ ([overlap formula](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/bray-curtis-dissimilarity/bray-curtis-eq-one-sub-overlap.md)); for non-negative vectors it [lies in $[0, 1]$](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/bray-curtis-dissimilarity/bray-curtis-bounds.md), and, with positive combined total, it is [$0$ exactly when $x = y$](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/bray-curtis-dissimilarity/bray-curtis-eq-zero-iff.md) and [$1$ exactly when the positive supports are disjoint](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/bray-curtis-dissimilarity/bray-curtis-eq-one-iff.md); it is [invariant under a common positive rescaling](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/bray-curtis-dissimilarity/bray-curtis-mul.md); and for vectors with the same positive total it is the [total variation distance between the relative abundance vectors](../../../../../../Probability/convergence-of-measures/distances-between-probability-measures/bray-curtis-dissimilarity/bray-curtis-eq-tv-dist-of-sum-eq.md).

## Sources

- Human Microbiome Project Consortium. Structure, function and diversity of the healthy human microbiome. *Nature* 486:207-214 (2012), Figure 1B and Figure 3D, between-sample beta diversity. DOI <https://doi.org/10.1038/nature11234>. PMCID PMC3564958.
- Bray JR, Curtis JT. An ordination of the upland forest communities of southern Wisconsin. *Ecological Monographs* 27:325-349 (1957). DOI <https://doi.org/10.2307/1942268>.

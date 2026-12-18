# Nadeau-Taylor random breakage model of conserved segment lengths

If chromosomal breakpoints fall uniformly at random, conserved segment lengths are approximately exponential, and the true length of a segment carrying n markers is estimated without bias by scaling the observed marker span by (n+1)/(n−1).

Model a genome of length $L$ as an interval cut at $r$ independent uniform breakpoints into $r+1$ conserved segments, and place markers independently and uniformly. For a segment of length $x$ carrying $m\ge2$ markers, let $Y$ be the distance between its outermost markers.

**Theorem (Nadeau–Taylor, 1984).** Under the hypotheses above, segment lengths are approximately exponential with mean $L/(r+1)$ when $r$ is large, and conditionally on $x$ and $m$

$$
\mathbb E\,[\,Y\mid x,m\,]=x\,\frac{m-1}{m+1},\qquad \widehat x=Y\,\frac{m+1}{m-1}\ \text{is unbiased for }x .
$$

Applying this correction to segments detected by at least two markers gives an estimate of the number of rearrangement breakpoints separating two genomes; applied to human and mouse it suggested roughly 180 conserved segments.

## Depends on

None.

## Proof depends on

- [Order statistics of uniform variables have beta laws](../../../../Probability/distributions/continuous/has-law-order-statistic-beta-measure.md)
- [Intermutation distances of a Poisson process are interarrival times](../../../cancer-genomics/regional-somatic-mutation-burden/intermutation-distance-poisson-mutation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Uniform random breakage model and segment length distribution.
2. Correction for segments detected only when containing marker genes.
3. Estimator of the number of conserved segments and its variance.

## Sources

- [J. H. Nadeau and B. A. Taylor, *Lengths of chromosomal segments conserved since divergence of man and mouse.*, Proceedings of the National Academy of Sciences (1984)](https://doi.org/10.1073/pnas.81.3.814)

# Pooled-frequency GRM bias for independent individuals

Take **distinct, independent** individuals with allele counts $X_i,X_j$
and means $2p_1,2p_2$, where $p_1,p_2\in[0,1]$.
Use the fixed, equal-mixture reference frequency
$\bar p=(p_1+p_2)/2\in(0,1)$, not a frequency estimated from this same
pair. For the single-locus [GRM formula](../../../quantitative-genetics/genomic-relationship-matrices/grm.md),

$$\mathbb E\frac{(X_i-2\bar p)(X_j-2\bar p)}{2\bar p(1-\bar p)}
=-\frac{(p_1-p_2)^2}{2\bar p(1-\bar p)}.$$

For two independent individuals both from the first population, still
using this same fixed reference frequency, the expectation is
$+(p_1-p_2)^2/(2\bar p(1-\bar p))$; the second population has the same
within-population expectation. Both biases vanish when $p_1=p_2$ and
have strict indicated signs when $p_1\ne p_2$.
They are proportional to the single-locus squared frequency difference,
the point-mass-locus specialization of [f2](f2.md).

## Depends on

- [Mean allele frequency](mean-freq.md): the pooled reference $\bar p$ with weights $1/2,1/2$.
- [Single-locus GRM expression](../../../quantitative-genetics/genomic-relationship-matrices/grm.md): the centering and normalization at $\bar p$, not the common-frequency model.
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md): independence of the two counts in each pair.
- [f2](f2.md): the integral of the squared frequency difference over loci.
- [Point mass](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md): the distribution concentrated at one locus.

## Proof depends on

- [Product expectation for independent variables](../../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md): factorization after separate measurable transformations.
- [Mean of an affine image](../../../../Probability/statistical-estimation/item-response-and-measurement-models/item-response-models/scales-of-measurement/integral-const-mul-add-const.md): the mean after a fixed shift or scaling.
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md): evaluation of $f_2$ on a one-point locus space.

## Background

- [Unbiasedness under a common-frequency IBD model](../../../quantitative-genetics/genomic-relationship-matrices/integral-grm.md): the comparison case in which both counts have mean twice the reference frequency.

## Expansion

- The centered cross moment for independent allele counts $X,Y$ with
  means $2p_a,2p_b$ for $a,b\in\{1,2\}$, including $a=b$:
  $\mathbb E[(X-2\bar p)(Y-2\bar p)]=4(p_a-\bar p)(p_b-\bar p)$.

## Sources

- A. Manichaikul, J. C. Mychaleckyj, S. S. Rich, K. Daly, M. Sale and W.-M. Chen, "Robust relationship inference in genome-wide association studies", Bioinformatics 26 (2010), 2867–2873, <https://doi.org/10.1093/bioinformatics/btq559>. The expectation is derived above.

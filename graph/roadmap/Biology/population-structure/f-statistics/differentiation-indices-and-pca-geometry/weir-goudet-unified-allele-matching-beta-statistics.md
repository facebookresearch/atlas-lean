# Weir and Goudet's unified allele-matching characterisation of population structure and relatedness

Population-structure and relatedness coefficients are relative allele-matching probabilities, and the matching-proportion statistic estimates $(\theta_W - \theta_B)/(1-\theta_B)$ without bias in the ratio of expectations.

Consider units $i$ (individuals or populations) and let $\theta_W$ be the average probability that two distinct alleles drawn within a unit are identical by descent, and $\theta_B$ the average for alleles drawn from different units, both relative to an arbitrary reference. At a locus with allele frequencies $p_u$ in the reference, let $M_W$ and $M_B$ be the observed proportions of matching allele pairs within and between units.

**Theorem (Weir and Goudet, 2017).** With $S = \sum_u p_u^2 \lt 1$ and $\theta_B \lt 1$, so that $1 - \mathbb E[M_B] = (1-\theta_B)(1-S) \gt 0$, $\mathbb E[M_W] = \theta_W + (1-\theta_W)S$ and $\mathbb E[M_B] = \theta_B + (1-\theta_B)S$, so

$$
\frac{\mathbb E[M_W] - \mathbb E[M_B]}{1 - \mathbb E[M_B]} = \frac{\theta_W - \theta_B}{1 - \theta_B} =: \beta_W,
$$

which does not depend on the allele frequencies. The statistic $\hat\beta_W = (M_W - M_B)/(1 - M_B)$, averaged over independent loci as a ratio of sums, therefore estimates $\beta_W$ consistently as the number of loci grows, by laws of large numbers for the numerator and denominator sums, provided the average of $(1-\theta_B)(1-S_l)$ over loci stays bounded away from $0$; this unifies estimation of $F_{ST}$, inbreeding and kinship and shows that these coefficients are identifiable only relative to the average over a reference set of units.

## Depends on

- [Kinship coefficient by Malécot's recursion](../../../quantitative-genetics/pedigree-kinship-and-inbreeding/kinship.md)
- [Weir–Cockerham estimator of $\theta$ (moment estimator of $F_{ST}$)](../../wright-s-f-statistics/weir-cockerham-theta-estimator.md)

## Proof depends on

- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Slutsky's theorem (ratio form)](../../../../Probability/statistical-estimation/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Allele-matching probabilities within and between units under a general coancestry model.
2. Expectations of matching proportions and cancellation of the allele-frequency term in the relative coefficient.
3. Ratio-of-sums estimators over loci and the special cases $F_{ST}$, $F_{IS}$ and kinship.

## Sources

- [Weir and Goudet, *A Unified Characterization of Population Structure and Relatedness*, Genetics (2017)](https://doi.org/10.1534/genetics.116.198424)

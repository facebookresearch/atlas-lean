# Donnelly and Tavare's theorem on the ages of alleles in the infinitely-many-alleles coalescent

In the neutral infinitely-many-alleles coalescent, ordering alleles by age is equivalent in law to size-biased ordering, and the oldest allele is in a sample of size $n$ with probability $n/(n+\theta)$.

Let $\theta \gt 0$ and consider a sample of $n \ge 1$ genes from a stationary neutral population under the infinitely-many-alleles model with scaled mutation rate $\theta$, whose genealogy is Kingman's coalescent with mutations at rate $\theta/2$ per lineage. Label the alleles present in the sample in order of decreasing age, where the age of an allele is the time back to the mutation that created it.

**Theorem (Donnelly and Tavaré, 1986).** The vector of sample frequencies of the alleles taken in order of decreasing age has the same law as the sizes of the blocks of the Ewens partition with parameter $\theta$ listed in size-biased order. In the population limit the frequencies in age order follow the $\mathrm{GEM}(\theta)$ law, and the probability that the oldest allele in the population is represented in the sample equals

$$
P(\text{oldest allele appears in the sample}) = \frac{n}{n+\theta}.
$$

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)
- [The GEM law](../../../../Probability/bayesian-statistics/the-gem-and-poisson-dirichlet-laws-on-sequences/gem-measure.md)

## Proof depends on

- [Paintbox sampling from GEM weights gives the Ewens partition](../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/paintbox-sampling-from-gem-gives-the-ewens-partition.md)
- [Hoppe's urn generates the Ewens sampling formula](../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/hoppe-law-eq-ewens-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kingman's coalescent with infinitely-many-alleles mutation and the definition of allele ages.
2. Construction showing that removing lineages in the coalescent with killing reproduces size-biased sampling of the Ewens partition.
3. The $\mathrm{GEM}(\theta)$ limit of age-ordered frequencies and the formula $n/(n+\theta)$.

## Sources

- [Donnelly and Tavaré, *The ages of alleles and a coalescent*, Advances in Applied Probability (1986)](https://doi.org/10.2307/1427237)

# Pudovkin-Zaykin-Hedgecock heterozygote-excess estimator of the effective number of breeders

Offspring of few breeders show a heterozygote excess of relative size about $1/(2N_e)$, which gives the estimator $\hat N_e = 1/(2D) + 1/(2(D+1))$ of the effective number of breeders.

Consider a cohort of offspring produced by random union of gametes from $N_m$ male and $N_f$ female breeders drawn from a large population, at a biallelic or multiallelic locus, and let $D = (H_o - H_e)/H_e$ be the relative excess of observed heterozygosity $H_o$ over the Hardy-Weinberg expectation $H_e$ computed from the offspring allele frequencies, defined at loci polymorphic in the offspring, where $H_e \gt 0$. Let $N_e = 4N_mN_f/(N_m + N_f)$.

**Theorem (Pudovkin, Zaykin and Hedgecock, 1996).** Because allele frequencies differ by chance between male and female parents, to first order

$$
\mathbb E[D] \approx \frac{1}{8N_m} + \frac{1}{8N_f} = \frac{1}{2N_e}, \qquad \hat N_e = \frac{1}{2D} + \frac{1}{2(D+1)},
$$

where the second term in $\hat N_e$ corrects the first-order inversion; the estimator is applied to a multilocus average $\bar D$ and only when $\bar D \gt 0$, a nonpositive average giving an infinite estimate, and the expectation formula is a first-order approximation in $1/N_m$ and $1/N_f$. The source studies the bias and variance of $\hat N_e$ and shows that it is informative only when the number of breeders is small.

## Depends on

- [Heterozygote excess for female and male allele frequencies](../../population-genetics/unequal-allele-frequencies-in-the-sexes-and-x-li/heterozygote-excess-eq.md)
- [Inbreeding, variance and eigenvalue effective population sizes](../../population-genetics/effective-population-size/effective-population-size-definitions.md)

## Proof depends on

- [Hardy–Weinberg equilibrium](../../population-genetics/hardy-weinberg-law/offspring-offspring.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Allele-frequency differences between male and female breeders in finite parental samples.
2. Expected heterozygote excess among offspring in terms of the numbers of male and female breeders.
3. The estimator $\hat N_e$ and its sampling properties.

## Sources

- [Pudovkin, Zaykin and Hedgecock, *On the Potential for Estimating the Effective Number of Breeders From Heterozygote-Excess in Progeny*, Genetics (1996)](https://doi.org/10.1093/genetics/144.1.383)

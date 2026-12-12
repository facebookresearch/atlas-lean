# Nei-Tajima and Waples temporal method: expected standardized variance of allele-frequency change and its effective-size estimator

The standardised variance of allele-frequency change between samples $t$ generations apart has expectation $1-(1-1/(2N_e))^t$ plus explicit sampling terms, giving the temporal estimator of effective size.

Let a population of effective size $N_e$ evolve by Wright-Fisher drift for $t \ge 1$ generations between two samples of $S_0$ and $S_t$ diploid individuals taken under sampling plan II (individuals sampled with replacement or after reproduction). For a biallelic locus with sample frequencies $x$ and $y$, let $F = (x-y)^2/\bigl(\tfrac{x+y}{2} - xy\bigr)$, averaged over independent alleles and loci, excluding loci with $x = y \in \{0,1\}$, at which the denominator vanishes.

**Theorem (Nei and Tajima, 1981; Waples, 1989).** To first order in $1/N_e$ and in the reciprocal sample sizes,

$$
\mathbb E[F] \approx 1 - \Bigl(1 - \frac{1}{2N_e}\Bigr)^{t} + \frac{1}{2S_0} + \frac{1}{2S_t}, \qquad \hat N_e = \frac{t}{2\bigl(F - \frac{1}{2S_0} - \frac{1}{2S_t}\bigr)}.
$$

The estimate is defined only when $F \gt 1/(2S_0) + 1/(2S_t)$; otherwise the sampling correction leaves a nonpositive denominator and the estimate is reported as infinite. Because $F$ is random, $\hat N_e$ is a moment estimator based on the first-order expectation, not an unbiased estimator. Waples shows that $n'F/\mathbb E[F]$ is approximately chi-square with $n'$ degrees of freedom, where $n'$ is the number of independent alleles over loci, which gives confidence intervals for $N_e$; under sampling plan I (sampling before reproduction without replacement) the expectation of $F$ contains the additional term $-1/N$ for census size $N$.

## Depends on

- [Inbreeding, variance and eigenvalue effective population sizes](../../population-genetics/effective-population-size/effective-population-size-definitions.md)
- [Fixation index of equally weighted subpopulations](../../population-structure/wright-s-f-statistics/fst.md)

## Proof depends on

- [Geometric decay of heterozygosity under Wright–Fisher drift](../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)
- [Chi-square distribution](../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Wright-Fisher drift of allele frequencies and binomial sampling under sampling plans I and II.
2. Expectation of the standardised variance $F$ combining drift and sampling variance.
3. Moment estimator of $N_e$ and its approximate chi-square sampling distribution.

## Sources

- [Nei and Tajima, *Genetic drift and estimation of effective population size*, Genetics (1981)](https://doi.org/10.1093/genetics/98.3.625)
- [Waples, *A generalized approach for estimating effective population size from temporal changes in allele frequency*, Genetics (1989)](https://doi.org/10.1093/genetics/121.2.379)

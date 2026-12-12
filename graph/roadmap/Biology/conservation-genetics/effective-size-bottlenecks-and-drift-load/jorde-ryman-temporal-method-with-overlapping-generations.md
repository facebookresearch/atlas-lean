# Jorde and Ryman's temporal method for populations with overlapping generations

For an age-structured population sampled in consecutive cohorts of newborns, the temporal method is corrected by a life-history constant $C$ and the generation length $T$, giving a moment estimator of $N_e$.

Consider an age-structured population of constant size and constant age-specific survival and birth rates, with stable age distribution, generation length $T$ and $N_1$ newborns per time interval. In each of two consecutive time intervals a sample of $S$ distinct newborns, $1 \le S \le N_1$, is drawn without replacement from that interval's cohort, and sampled individuals are returned to the population and remain available for reproduction (nonlethal sampling, sampling plan I); and $\hat F$ is the standardised variance of allele-frequency change between the two samples, averaged over independent neutral loci.

**Theorem (Jorde and Ryman, 1995).** For consecutive cohorts, frequency change is not determined by $N_e$ alone but also by the age-specific survival and birth rates, and the temporal estimator becomes

$$
\hat N_e = \frac{C}{2T\bigl(\hat F - 1/S + 1/N_1\bigr)},
$$

where $C \gt 0$ is a constant determined by the life history through the recurrence formulas (10)-(13) and (23) of Jorde and Ryman, which converge to a constant for each life-history scenario; this is the form restated by Waples and Yokota (2007, equation 12). The term $-1/S + 1/N_1$ is the finite-cohort sampling correction for samples without replacement, which vanishes when the whole cohort is sampled ($S = N_1$). The estimate is defined when $\hat F \gt 1/S - 1/N_1$ and is a moment estimator, not an unbiased one. The formula is stated for consecutive cohorts only; other sampling intervals require a modified correction factor, which is not given here. Waples and Yokota report, by simulation, that it is asymptotically accurate for large samples and biased upward for small ones.

## Depends on

- [Leslie matrix](../../population-dynamics/leslie-matrix-model/leslie-matrix.md)
- [Effective population size with overlapping generations](../../population-genetics/effective-population-size/effective-size-with-overlapping-generations.md)

## Proof depends on

- [Geometric decay of heterozygosity under Wright–Fisher drift](../../population-genetics/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)
- [Perron-Frobenius for primitive stochastic matrices](../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/perron-frobenius-primitive.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Leslie-matrix demography with constant size and the recursions for the variances and covariances of allele frequencies among age classes.
2. The relation between the expected frequency change of consecutive newborn cohorts, $N_e$, the generation length and the life-history constant $C$.
3. The finite-cohort sampling correction for samples drawn without replacement and returned, the moment estimator for consecutive cohorts and the iterative computation of $C$.

## Sources

- [Jorde and Ryman, *Temporal allele frequency change and estimation of effective size in populations with overlapping generations*, Genetics (1995)](https://doi.org/10.1093/genetics/139.2.1077)

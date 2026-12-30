# Inbreeding, variance and eigenvalue effective population sizes

For a model of a diploid population at one biallelic neutral locus, three effective population sizes compare a
one-generation change with that of a Wright–Fisher population of $N_e$ diploids ($2N_e$ gene copies):

- the [inbreeding effective size](definitions-of-effective-population-size/inbreeding-effective-size-over-one-generation.md) $N_e^{(i)}$;
- the [variance effective size](definitions-of-effective-population-size/variance-effective-size-over-one-generation.md) $N_e^{(v)}$;
- the [eigenvalue effective size](definitions-of-effective-population-size/eigenvalue-effective-size.md) $N_e^{(e)}$.

For the diploid Wright–Fisher model with $2N$ gene copies all three equal $N$: two distinct copies come from the
same parental copy with probability $1/(2N)$, the binomial resampling of the
[Wright–Fisher matrix](../wright-fisher-markov-chain/wright-fisher.md) has conditional variance $p(1 - p)/(2N)$, and expected heterozygosity
[decays by the factor](../wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md) $1 - 1/(2N)$. In other models the three can differ.
For a model with $M$ gene copies per generation, haploid or diploid, the definitions are
read with $2N_e$ replaced by the number $M_e$ of gene copies of the comparison Wright–Fisher population; a
haploid Wright–Fisher population of $M$ genes has $M_e = M$, the same as $N_e = M/2$ diploids.

## Depends on

- [Inbreeding effective size over one generation](definitions-of-effective-population-size/inbreeding-effective-size-over-one-generation.md)
- [Variance effective size over one generation](definitions-of-effective-population-size/variance-effective-size-over-one-generation.md)
- [Eigenvalue effective size](definitions-of-effective-population-size/eigenvalue-effective-size.md)
- [Probability of non-identity by descent under fluctuating population size](non-identity-prob.md)
- [Neutral Wright–Fisher transition matrix](../wright-fisher-markov-chain/wright-fisher.md)
- [Geometric decay of heterozygosity under Wright–Fisher drift](../wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md)

## Proof depends on

- [Effective population size under fluctuating population size](effective-size-under-fluctuating-population-size.md)
- [Probability of no coalescence in one Wright–Fisher generation](../../coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/no-coal-prob.md)
- [Neutral Wright–Fisher frequency moments](../wright-fisher-markov-chain/independent-drift-moments.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VI.6 (effective population number as the size of an idealized population with the same rate of inbreeding or of increase of variance; inbreeding and variance effective numbers, after Crow (1954); the asymptotic multiplier of non-identity, Eq. (VI-28); Ewens's (1982) eigenvalue effective size as a rigorization of the variance effective number).

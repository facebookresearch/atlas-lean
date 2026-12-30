# Inbreeding effective size over one generation

For a model of a diploid population at one biallelic neutral locus, the **inbreeding effective size** $N_e^{(i)}$ compares a
one-generation change with that of a Wright–Fisher population of $N_e^{(i)}$ diploids ($2N_e^{(i)}$ gene copies). It is
defined by

$$1 - F_{t+1} = \Bigl(1 - \frac{1}{2N_e^{(i)}}\Bigr)(1 - F_t),$$

where $F_t$ is the probability that two distinct gene copies of generation $t$ are identical by descent. The definition
applies only where the stated recursion holds. For a model with $M$ gene copies per generation, haploid or diploid, it is
read with $2N_e^{(i)}$ replaced by the number $M_e$ of gene copies of the comparison Wright–Fisher population.

## Depends on

- [Identity by descent under a Wright–Fisher genealogy](../identical-by-descent.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), Section VI.6 (effective population number as the size of an idealized population with the same rate of inbreeding or of increase of variance; inbreeding and variance effective numbers, after Crow (1954)).

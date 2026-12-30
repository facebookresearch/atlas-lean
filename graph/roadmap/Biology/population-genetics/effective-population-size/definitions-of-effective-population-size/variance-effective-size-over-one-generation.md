# Variance effective size over one generation

For a model of a diploid population at one biallelic neutral locus, the **variance effective size** $N_e^{(v)}$ compares a
one-generation change with that of a Wright–Fisher population of $N_e^{(v)}$ diploids ($2N_e^{(v)}$ gene copies). It is
defined by

$$\operatorname{Var}(p_{t+1} \mid p_t) = \frac{p_t (1 - p_t)}{2 N_e^{(v)}},$$

where $p_t$ is the allele frequency in generation $t$. The definition applies only where the stated conditional variance
holds. For a model with $M$ gene copies per generation, haploid or diploid, it is read with $2N_e^{(v)}$ replaced by the
number $M_e$ of gene copies of the comparison Wright–Fisher population.

## Depends on

- [Neutral Wright–Fisher transition matrix](../../wright-fisher-markov-chain/wright-fisher.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), Section VI.6 (effective population number as the size of an idealized population with the same rate of inbreeding or of increase of variance; inbreeding and variance effective numbers, after Crow (1954)).

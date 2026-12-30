# Eigenvalue effective size

For a model of a diploid population at one biallelic neutral locus, the **eigenvalue effective size** $N_e^{(e)}$ compares a
one-generation change with that of a Wright–Fisher population of $N_e^{(e)}$ diploids ($2N_e^{(e)}$ gene copies). It is
defined by

$$\lambda = 1 - \frac{1}{2 N_e^{(e)}},$$

where $\lambda$ is the asymptotic multiplier of non-identity, the largest eigenvalue below $1$ of the linear recursion for the
expected heterozygosity (or for the vector of non-identity probabilities). The definition applies only where the stated
recursion holds. For a model with $M$ gene copies per generation, haploid or diploid, it is read with $2N_e^{(e)}$ replaced by
the number $M_e$ of gene copies of the comparison Wright–Fisher population.

Ewens's eigenvalue effective size is defined instead from the leading non-unit eigenvalue of the transition matrix of the
population's Markov chain; the two readings are not identified here.

## Depends on

- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Heterozygosity of a Wright–Fisher state](../../wright-fisher-markov-chain/heterozygosity.md)
- [Identity by descent under a Wright–Fisher genealogy](../identical-by-descent.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), Section VI.6 (the asymptotic multiplier of non-identity, Eq. (VI-28); Ewens's (1982) eigenvalue effective size as a rigorization of the variance effective number).

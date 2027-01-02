# Hidden Markov likelihood for allele-frequency time series

This node covers likelihood inference of effective population size and selection coefficient from
allele frequencies sampled at several times at one diallelic locus. Bollback, York and Nielsen (2008)
compute transition probabilities of the allele frequency by a numerical solution of the diffusion
process and assume independent binomial sampling from it at each sampling time, which gives a hidden
Markov likelihood. The corresponding finite-population model replaces the diffusion transition by the
Wright–Fisher chain with selection on the possible allele counts.

## Depends on

- [Binomial observation law for temporal allele counts](binomial-observation-law-for-temporal-allele-counts.md)

## Expansion


The binomial observation law specifies the sampling probabilities once the hidden frequencies are given. The finite-population expansion still needs to specify the selected Wright–Fisher transition law and specialize the [forward recursion for allele-frequency time series with absorbing transitions](temporal-sampling-likelihood.md) to that law and these emissions. It must then prove that the likelihood is continuous in the selection coefficient and attains a maximum on a nonempty compact interval of admissible coefficients. The diffusion approximation and any consistency statement require separate pages with their own regimes.

## Sources

- J. P. Bollback, T. L. York and R. Nielsen, "Estimation of $2N_e s$ from temporal allele frequency
  data", Genetics 179 (2008), 497–502, <https://doi.org/10.1534/genetics.107.085019>.

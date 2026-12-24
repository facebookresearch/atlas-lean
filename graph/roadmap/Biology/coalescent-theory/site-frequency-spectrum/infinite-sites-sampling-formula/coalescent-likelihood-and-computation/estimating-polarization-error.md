# Estimating polarization error from the unfolded spectrum

Consider the model of Zeng, Jackson and Barton without divergence data. Sample $n \ge 2$ gene copies at each of $K \ge 1$ loci. Assume neutrality, infinite-sites mutation and free recombination between sites. Write $\Theta$ for the parameters of the locus-specific mutation rates and [piecewise-constant population sizes](../../site-frequency-spectrum-under-variable-populatio/piecewise-history.md), with change times shared across loci. For locus $k$, let $\psi_{k,i}(\Theta)>0$ be the [expected number of sites](../../site-frequency-spectrum-under-variable-populatio/variable-sfs.md) with $i$ derived copies before polarization error, and let $d_{k,i}$ be the observed nonnegative integer count in that class.

Fit a [misorientation probability](misorientation-model.md) $\varepsilon_k \in [0,1]$ for each locus. For $1 \le k \le K$ and $1 \le i < n$, use the means

$$\psi^*_{k,i} = (1-\varepsilon_k)\psi_{k,i}(\Theta) + \varepsilon_k\psi_{k,n-i}(\Theta).$$

The error-adjusted [Poisson log-likelihood](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/poisson-log-lik.md) is

$$\ell(\Theta,\varepsilon;d) = \sum_{k=1}^K \sum_{i=1}^{n-1} \left(d_{k,i}\log\psi^*_{k,i} - \psi^*_{k,i} - \log(d_{k,i}!)\right).$$

The joint fit consists of the pairs $(\Theta,\varepsilon)$ that maximize this function over the model parameters, with $\varepsilon=(\varepsilon_1,\ldots,\varepsilon_K)$.

## Depends on

- [Misorientation of a segregating site](misorientation-model.md)
- [Piecewise-constant population-size history](../../site-frequency-spectrum-under-variable-populatio/piecewise-history.md)
- [Expected site frequency spectrum under variable population size](../../site-frequency-spectrum-under-variable-populatio/variable-sfs.md)
- [Poisson log-likelihood of counts](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/poisson-log-lik.md)

## Proof depends on

- [Expected unfolded counts after polarization](expected-unfolded-counts-after-polarization.md)

## Sources

- K. Zeng, B. C. Jackson and H. J. Barton, *Methods for Estimating Demography and Detecting Between-Locus Differences in the Effective Population Size and Mutation Rate*, Molecular Biology and Evolution 36 (2019), 423–433, New Approach, The General Model without Divergence Data and Dealing with Polarization Errors, Eq. (1) and the paragraph following it; Materials and Methods, Further Details of the Models, Eqs. (2) and (7) and the final paragraph on replacing the means in Eqs. (7)–(9). <https://pmc.ncbi.nlm.nih.gov/articles/PMC6409433/#sec18>

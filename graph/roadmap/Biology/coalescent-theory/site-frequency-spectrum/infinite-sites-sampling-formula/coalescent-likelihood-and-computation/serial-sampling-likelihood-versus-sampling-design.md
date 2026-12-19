# Preferential sampling and the serial-sampling likelihood

Coalescent likelihoods for serially sampled sequences usually condition on the sampling times, implicitly assuming that they are fixed by the sampling protocol or that their distribution does not depend on the population size. Karcher et al. (2016) model preferential sampling by taking the sampling times as an inhomogeneous Poisson process on a fixed window $[0, s_0]$ with intensity $\lambda(t) = e^{\beta_0}N_\gamma(t)^{\beta_1}$, a power of the effective population size $N_\gamma$, which adds to the coalescent likelihood the sampling log-likelihood

$$\log \Pr(s \mid \gamma, \beta_0, \beta_1) = C + n\beta_0 + \sum_{i=1}^n \beta_1 \log N_\gamma(s_i) - \int_0^{s_0} e^{\beta_0} N_\gamma(r)^{\beta_1}\, dr;$$

$\beta_1 = 0$ gives sampling times independent of $N_\gamma$ and $\beta_1 = 1$ an intensity proportional to it. The form $e^{\beta_0}N_\gamma(t)^{\beta_1}$, with the term $n\beta_0$ above, is the parametrization of the published article; the arXiv text of Karcher et al. writes the intensity as $\beta_0N_\gamma(t)^{\beta_1}$ with $\beta_0 > 0$. Their simulations show that when sampling times depend on the effective population size, methods that condition on them without this term can be systematically biased, and that including it reduces bias and improves precision. The coalescent factor itself is unchanged: the genealogy depends on the sampling times, so it is conditioned on $s$, and $s$ contributes its own Poisson likelihood.

## Depends on

- [Heterochronous Λ-coalescent likelihood with variable effective population size](../../../multiple-merger-coalescents/multiple-merger-coalescent-inference-of-effective-population-size/heterochronous-lambda-coalescent-likelihood-with-variable-effective-population-size.md)

## Proof depends on

- [Binned counts under preferential sampling](binned-counts-under-preferential-sampling.md)
- [Posterior factorization under preferential sampling](preferential-sampling-posterior-factorization.md)
- [Posterior reduction when sampling is independent of population size](posterior-reduction-for-independent-sampling.md)

## Expansion


Use the [heterochronous coalescent likelihood](../../../multiple-merger-coalescents/multiple-merger-coalescent-inference-of-effective-population-size/heterochronous-lambda-coalescent-likelihood-with-variable-effective-population-size.md) for the genealogy conditional on the sampling schedule. The [binned Poisson likelihood](binned-counts-under-preferential-sampling.md) covers observations recorded at limited time resolution. The [posterior factorization](preferential-sampling-posterior-factorization.md) combines the genealogy and sampling likelihoods, and the [posterior reduction](posterior-reduction-for-independent-sampling.md) identifies when the sampling likelihood can be omitted for population-size inference. Two steps remain: derive the continuous inhomogeneous Poisson likelihood for the exact sampling times on $[0,s_0]$, and give an explicit population history and sampling intensity for which the estimators with and without the sampling factor have different expectations. The simulation study estimates summaries by Monte Carlo rather than calculating that difference exactly.

## Sources

- M. D. Karcher, J. A. Palacios, T. Bedford, M. A. Suchard and V. N. Minin, Quantifying and mitigating the effect of preferential sampling on phylodynamic inference, PLoS Comput. Biol. 12 (2016), e1004789, abstract and Methods (sampling model and sampling log-likelihood). <https://doi.org/10.1371/journal.pcbi.1004789>

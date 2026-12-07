# Degenerate Gaussian prior on log gene means

In a multiplicative count model for single-cell data without spike-in genes, the gene means and the cell scale factors are identified only up to a common scale. This page gives the prior law of the log gene means that an iid log-normal prior has once it is conditioned on a geometric-mean identifiability restriction.

In a multiplicative count model $X_{ijk} \sim \mathrm{Poisson}(\nu_{jk}\mu_i\rho_{ijk})$ for gene $i \in \{1,\dots,q\}$, cell $j$ and batch $k$, with $\nu_{jk} \sim \mathrm{Gamma}(1/\theta_k, 1/(s_{jk}\theta_k))$ and $\rho_{ijk} \sim \mathrm{Gamma}(1/\delta_i, 1/\delta_i)$, the scale of the cell factors $s_{jk}$ and of the gene means $\mu_i$ is not identifiable. It is fixed by the restriction

$$\Big(\prod_{i=1}^q \mu_i\Big)^{1/q} = \mu_0 \iff \frac1q \sum_{i=1}^q \log\mu_i = \log\mu_0 .$$

Here $X_{ijk}$ is the count of gene $i$ in cell $j$ of batch $k$, $q$ is the number of genes, $\mu_i > 0$ is the mean expression of gene $i$, $s_{jk}$ is a cell-specific normalisation parameter, $\theta_k$ is a batch-specific technical over-dispersion parameter, $\delta_i$ is the over-dispersion of gene $i$, and $\mu_0 > 0$ is a fixed known value. The number $a_\mu^2 > 0$ is the prior variance of each $\log\mu_i$. We write $\log\boldsymbol\mu = (\log\mu_1,\dots,\log\mu_q)'$, $\mathbf 1_q$ for the $q$-dimensional vector of ones and $I_q$ for the $q \times q$ identity matrix. $\mathcal N(m, v)$ is the univariate normal law with mean $m$ and variance $v$, and $\log\text{-}\mathcal N(0, a_\mu^2)$ is the law of a positive variable whose logarithm has law $\mathcal N(0, a_\mu^2)$. $\mathcal N_q(\mathbf m, \Sigma)$ is the $q$-dimensional normal law with mean vector $\mathbf m$ and covariance matrix $\Sigma$, where $\Sigma$ may be singular.

**Proposition.** The prior $\mu_i \overset{\text{iid}}{\sim} \log\text{-}\mathcal N(0, a_\mu^2)$ conditioned on the restriction is $\log\boldsymbol\mu \sim \mathcal N_q\Big(\log(\mu_0)\,\mathbf 1_q,\; a_\mu^2\big(I_q - \tfrac1q \mathbf 1_q \mathbf 1_q'\big)\Big)$, a degenerate normal law supported on the hyperplane of the restriction.

## Depends on

- [Log-normal distribution](../../../../../Probability/distributions/continuous/log-normal-distribution/log-normal-measure.md)

## Proof depends on

- [Gaussian conditioning (Schur complement)](../../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-multivariate-gaussian.md)

## Expansion

With $M = \sum_i \log\mu_i$, the pair $(\log\boldsymbol\mu, M)$ is jointly normal with $\mathrm{Cov}(\log\boldsymbol\mu, M) = a_\mu^2\mathbf 1_q$ and $\mathrm{Var}(M) = q a_\mu^2$. Gaussian conditioning on $M = q\log\mu_0$ gives the Proposition (as in West and Harrison's Theorem 8.2).

## Sources

- N. Eling, A. C. Richard, S. Richardson, J. C. Marioni, C. A. Vallejos, "Correcting the mean-variance dependency for differential variability testing using single-cell RNA sequencing data", Cell Systems 7(3) (2018) 284–294, STAR Methods, Proposition 1 (Equation 40), <https://doi.org/10.1016/j.cels.2018.06.011>, PMCID PMC6167088.

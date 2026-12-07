# Conditional law of one log gene mean

Under the degenerate Gaussian prior on the log gene means with a reference gene, a Gibbs-type sampler needs the prior law of one non-reference log gene mean given the others. This page gives that one-coordinate conditional law.

For genes $i \in \{1,\dots,q\}$ with mean expression $\mu_i > 0$, the restriction

$$\Big(\prod_{i=1}^q \mu_i\Big)^{1/q} = \mu_0 \iff \frac1q \sum_{i=1}^q \log\mu_i = \log\mu_0$$

fixes the scale of the gene means, with $\mu_0 > 0$ a fixed known value. Let $\log\boldsymbol\mu = (\log\mu_1,\dots,\log\mu_q)'$ have the degenerate law $\mathcal N_q\big(\log(\mu_0)\,\mathbf 1_q,\; a_\mu^2(I_q - \tfrac1q \mathbf 1_q \mathbf 1_q')\big)$ of [Degenerate Gaussian prior on log gene means](degenerate-gaussian-prior-on-log-gene-means.md), where $a_\mu^2 > 0$ is the prior variance of each $\log\mu_i$, $\mathbf 1_m$ is the $m$-dimensional vector of ones and $I_q$ is the $q \times q$ identity matrix. Let $r$ be a reference gene, as in [Reference-gene point-mass factorization](reference-gene-point-mass-factorization.md). For a vector $\boldsymbol\mu_{-i,r}$, $\log\boldsymbol\mu_{-i,r}$ is the vector of the logs of its entries.

**Proposition.** For $i \ne r$, with $\boldsymbol\mu_{-i,r}$ the vector without entries $i$ and $r$, $\log\mu_i \mid \log\boldsymbol\mu_{-i,r} \sim \mathcal N\Big(\tfrac12\big(q\log\mu_0 - \mathbf 1_{q-2}'\log\boldsymbol\mu_{-i,r}\big),\; \tfrac12 a_\mu^2\Big)$.

## Depends on

- [Degenerate Gaussian prior on log gene means](degenerate-gaussian-prior-on-log-gene-means.md)
- [Reference-gene point-mass factorization](reference-gene-point-mass-factorization.md)

## Proof depends on

- [Gaussian conditioning (Schur complement)](../../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-multivariate-gaussian.md)

## Expansion

The conditional law follows from the Sherman–Morrison inverse $(I_m - \tfrac1q\mathbf 1\mathbf 1')^{-1} = I_m + \tfrac{1}{q-m}\mathbf 1\mathbf 1'$. For $m = q-2$ the conditional variance equals $a_\mu^2/2$. A sampler therefore updates $\log\boldsymbol\mu_{-r}$ with these conditionals.

## Sources

- N. Eling, A. C. Richard, S. Richardson, J. C. Marioni, C. A. Vallejos, "Correcting the mean-variance dependency for differential variability testing using single-cell RNA sequencing data", Cell Systems 7(3) (2018) 284–294, STAR Methods, Proposition 3, <https://doi.org/10.1016/j.cels.2018.06.011>, PMCID PMC6167088.

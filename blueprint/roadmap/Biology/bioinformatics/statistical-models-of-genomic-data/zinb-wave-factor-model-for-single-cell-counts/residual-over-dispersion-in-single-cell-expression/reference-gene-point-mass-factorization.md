# Reference-gene point-mass factorization

The geometric-mean restriction on the gene means makes their Gaussian prior degenerate. This page answers how that prior splits, for a chosen reference gene, into a law for the other genes and a law for the reference gene, so that a sampler can work with a full-rank part.

For genes $i \in \{1,\dots,q\}$ with mean expression $\mu_i > 0$, the restriction

$$\Big(\prod_{i=1}^q \mu_i\Big)^{1/q} = \mu_0 \iff \frac1q \sum_{i=1}^q \log\mu_i = \log\mu_0$$

fixes the scale of the gene means, with $\mu_0 > 0$ a fixed known value. Let $\log\boldsymbol\mu = (\log\mu_1,\dots,\log\mu_q)'$ have the degenerate law $\mathcal N_q\big(\log(\mu_0)\,\mathbf 1_q,\; a_\mu^2(I_q - \tfrac1q \mathbf 1_q \mathbf 1_q')\big)$ of [Degenerate Gaussian prior on log gene means](degenerate-gaussian-prior-on-log-gene-means.md). Here $a_\mu^2 > 0$ is the prior variance of each $\log\mu_i$, $\mathbf 1_m$ is the $m$-dimensional vector of ones and $I_m$ is the $m \times m$ identity matrix. For a reference gene $r$ with $1 \le r \le q$, $\log\boldsymbol\mu_{-r} = (\log\mu_1,\dots,\log\mu_{r-1},\log\mu_{r+1},\dots,\log\mu_q)'$ is the vector without entry $r$.

**Proposition.** For any reference gene $r$, this law factorizes as $\log\boldsymbol\mu_{-r} \sim \mathcal N_{q-1}\big(\log(\mu_0)\mathbf 1_{q-1}, a_\mu^2(I_{q-1} - \tfrac1q\mathbf 1_{q-1}\mathbf 1_{q-1}')\big)$ and a point mass $\log\mu_r \mid \log\boldsymbol\mu_{-r} = q\log\mu_0 - \sum_{i \ne r}\log\mu_i$.

## Depends on

- [Degenerate Gaussian prior on log gene means](degenerate-gaussian-prior-on-log-gene-means.md)

## Proof depends on

- [Gaussian conditioning (Schur complement)](../../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-multivariate-gaussian.md)

## Expansion

The factorization follows from the Sherman–Morrison inverse $(I_m - \tfrac1q\mathbf 1\mathbf 1')^{-1} = I_m + \tfrac{1}{q-m}\mathbf 1\mathbf 1'$. For $m = q-1$ the conditional variance of $\log\mu_r$ vanishes. A sampler therefore updates $\log\boldsymbol\mu_{-r}$ and sets $\mu_r$ deterministically. Choosing $r$ at random in each iteration avoids distorting posterior inference for a fixed reference gene.

## Sources

- N. Eling, A. C. Richard, S. Richardson, J. C. Marioni, C. A. Vallejos, "Correcting the mean-variance dependency for differential variability testing using single-cell RNA sequencing data", Cell Systems 7(3) (2018) 284–294, STAR Methods, Proposition 2, <https://doi.org/10.1016/j.cels.2018.06.011>, PMCID PMC6167088.

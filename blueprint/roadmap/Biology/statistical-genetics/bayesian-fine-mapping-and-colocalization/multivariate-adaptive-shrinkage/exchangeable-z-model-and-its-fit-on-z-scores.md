# Exchangeable-Z model and its fit on Z-scores

This page describes the exchangeable-Z (EZ) variant of the mash model, in which effects may scale with their standard errors. It answers how this variant is fitted and what its outputs estimate.

For unit $j$ and condition $r$, $\hat b_{jr}$ is the observed estimate of the true effect $b_{jr}$, $\hat s_{jr}$ is its standard error and $z_{jr} = \hat b_{jr}/\hat s_{jr}$ is its $Z$-score. $b_j$ and $\hat b_j$ are the $R$-vectors of these effects and estimates. $S_j$ is the $R \times R$ diagonal matrix with diagonal elements $\hat s_{j1}, \dots, \hat s_{jR}$, $C$ is the correlation matrix of the measurements in the $R$ conditions, and $V_j = S_j C S_j$. $N_R(\,\cdot\,; \mu, \Sigma)$ denotes the multivariate normal density in $R$ dimensions with mean $\mu$ and covariance matrix $\Sigma$. Model (3) is the prior of the [mash model](mash-mixture-prior-and-marginal-likelihood.md), $p(b_j \mid \pi, U) = \sum_{k=1}^{K}\sum_{l=1}^{L} \pi_{k,l} N_R(b_j; 0, \omega_l U_k)$, with $\hat b_j \mid b_j \sim N_R(b_j, V_j)$; $g$ denotes this normal mixture. EE stands for "exchangeable effects". The lfsr is the [local false sign rate](local-false-sign-rate-and-its-lfdr-bound.md).

**Proposition.** Model (3) assumes $b_j$ independent of $V_j$ (EE). The EZ model instead places the mixture prior on $S_j^{-1}b_j$, that is $S_j^{-1}b_j \mid \pi, U, V_j \sim g$; in words, the exchangeable-Z (EZ) model puts the mixture prior on S_j^{-1} b_j. It is fitted by running the same procedure on $\hat b_{jr} = z_{jr}$ with $\hat s_{jr} = 1$ and the same $C$, and it yields lfsr values from $Z$-scores alone. Its posterior means estimate $S_j^{-1}b_j$.

## Depends on

- [The mash mixture prior and its marginal likelihood](mash-mixture-prior-and-marginal-likelihood.md)
- [Posterior of an effect vector in the mash model](posterior-of-an-effect-vector-in-the-mash-model.md)
- [Local false sign rate and its lfdr bound](local-false-sign-rate-and-its-lfdr-bound.md)

## Proof depends on

- [The mash mixture prior and its marginal likelihood](mash-mixture-prior-and-marginal-likelihood.md)

## Sources

- S. M. Urbut, G. Wang, P. Carbonetto and M. Stephens, "Flexible statistical methods for estimating and testing effects in genomic studies with multiple conditions", Nature Genetics 51 (2019), 187–195 (online 2018), Online Methods, "The EZ model, and applying mash to Z scores", <https://doi.org/10.1038/s41588-018-0268-8>, PMCID PMC6309609.

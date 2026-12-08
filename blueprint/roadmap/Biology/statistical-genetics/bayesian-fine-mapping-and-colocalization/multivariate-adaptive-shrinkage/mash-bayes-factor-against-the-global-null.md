# mash Bayes factor against the global null

This page defines the Bayes factor that mash computes for each unit. It summarizes the overall evidence that the unit has a nonzero effect in some condition, against the global null that all its effects are zero.

There are $R$ conditions. For unit $j$, $b_j$ is the $R$-vector of true effects and $\hat b_j$ is the $R$-vector of observed estimates, with error covariance $V_j = S_j C S_j$; here $S_j$ is the $R \times R$ diagonal matrix of the standard errors $\hat s_{j1}, \dots, \hat s_{jR}$ and $C$ is the correlation matrix of the measurements. $N_R(\,\cdot\,; \mu, \Sigma)$ denotes the multivariate normal density in $R$ dimensions with mean $\mu$ and covariance matrix $\Sigma$. In the [mash model](mash-mixture-prior-and-marginal-likelihood.md), $\hat b_j \mid b_j \sim N_R(b_j, V_j)$ and $b_j$ has the prior $\sum_{p=1}^{P} \hat\pi_p N_R(b_j; 0, \Sigma_p)$, where $\Sigma_p = \omega_l U_k$ for the pair $p = (k, l)$, $U = (U_1, \dots, U_K)$ is the list of covariance matrices, $\omega_l$ are the scaling factors and $\hat\pi$ are the fitted weights. The marginal likelihood of $\hat b_j$ is $p(\hat b_j \mid \hat\pi, U, V_j) = \sum_{p} \hat\pi_p N_R(\hat b_j; 0, \Sigma_p + V_j)$, and $N_R(\hat b_j; 0, V_j)$ is the density of $\hat b_j$ when $b_j = 0$.

**Definition.** The **Bayes factor** for $b_j \neq 0$ against the global null is $\mathrm{BF}_j = p(\hat b_j \mid \hat\pi, U, V_j)/N_R(\hat b_j; 0, V_j)$. This is the definition of the Bayes factor BF_j for a nonzero effect b_j against the global null b = 0.

## Depends on

- [The mash mixture prior and its marginal likelihood](mash-mixture-prior-and-marginal-likelihood.md)
- [Multivariate Gaussian density function](../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-pdfreal.md)

## Proof depends on

None.

## Sources

- S. M. Urbut, G. Wang, P. Carbonetto and M. Stephens, "Flexible statistical methods for estimating and testing effects in genomic studies with multiple conditions", Nature Genetics 51 (2019), 187–195 (online 2018), Online Methods, "Bayes Factors testing global null", <https://doi.org/10.1038/s41588-018-0268-8>, PMCID PMC6309609.

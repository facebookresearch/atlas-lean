# Posterior of an effect vector in the mash model

This page describes the posterior distribution of one effect vector in the mash model, given its observed estimates, their error covariance and the fitted mixture prior. It asks how the condition-by-condition data update each component of the prior and its weight.

There are $R$ conditions. For unit $j$, $b_j$ is the $R$-vector of true effects, with entries $b_{jr}$, and $\hat b_j$ is the $R$-vector of observed estimates $\hat b_{jr}$, with standard errors $\hat s_{jr}$. The error covariance is $V_j = S_j C S_j$, where $S_j$ is the $R \times R$ diagonal matrix with diagonal elements $\hat s_{j1}, \dots, \hat s_{jR}$ and $C$ is the correlation matrix of the measurements in the $R$ conditions. $N_R(\,\cdot\,; \mu, \Sigma)$ denotes the multivariate normal density in $R$ dimensions with mean $\mu$ and covariance matrix $\Sigma$. In the [mash model](mash-mixture-prior-and-marginal-likelihood.md), $\hat b_j \mid b_j \sim N_R(b_j, V_j)$ and $b_j$ has the prior $\sum_{p=1}^{P} \hat\pi_p N_R(b_j; 0, \Sigma_p)$. Here $p$ runs over the $P$ pairs $(k, l)$, $\Sigma_p = \omega_l U_k$ for a positive semidefinite covariance matrix $U_k$ (a pattern of effects) and a scaling factor $\omega_l$, and $\hat\pi_p$ are the fitted mixture weights. Every error covariance $V_j = S_j C S_j$ (and $V$ below) is assumed symmetric positive definite; this is what makes $V^{-1}$, $(U + V)^{-1}$ and the Gaussian densities $N_R(\,\cdot\,; 0, \Sigma_p + V_j)$ in the responsibilities well defined and nondegenerate for every positive semidefinite $U$ and $\Sigma_p$. The responsibility $\tilde\pi_{jp}$ of component $p$ for unit $j$ is the posterior probability of that component given $\hat b_j$,
$$\tilde\pi_{jp} = \frac{\hat\pi_p N_R(\hat b_j; 0, \Sigma_p + V_j)}{\sum_{p'} \hat\pi_{p'} N_R(\hat b_j; 0, \Sigma_{p'} + V_j)}.$$

**Theorem.** Let the mash model have fitted weights $\hat\pi$ and components $\Sigma_p$. Under a normal-mixture prior, the posterior of each effect vector is again a normal mixture. It has the component posteriors of Eqs. (6)–(7), the responsibilities $\tilde\pi_{jp}$, and the posterior mean and variance of Eq. (8). For a single component, if $b \sim N_R(0, U)$ with $U$ positive definite and $\hat b \mid b \sim N_R(b, V)$ then
$$b \mid \hat b \sim N_R(\tilde\mu, \tilde U), \qquad \tilde U = (U^{-1} + V^{-1})^{-1}, \quad \tilde\mu = \tilde U V^{-1}\hat b. \tag{6, 7}$$
We write $\tilde U(U, V)$ and $\tilde\mu(U, V, \hat b)$ for these. For singular $U$ (for example the rank-one components) the same posterior is $\tilde U = U - U(U + V)^{-1}U$, $\tilde\mu = U(U + V)^{-1}\hat b$. For the mixture,
$$p(b_j \mid \hat b_j, V_j, \hat\pi) = \sum_{p=1}^{P}\tilde\pi_{jp}\, N_R(b_j; \tilde\mu_{jp}, \tilde U_{jp}), \qquad \tilde\pi_{jp} = \frac{\hat\pi_p N_R(\hat b_j; 0, \Sigma_p + V_j)}{\sum_{p'} \hat\pi_{p'} N_R(\hat b_j; 0, \Sigma_{p'} + V_j)},$$
with $\tilde U_{jp} = \tilde U(\Sigma_p, V_j)$ and $\tilde\mu_{jp} = \tilde\mu(\Sigma_p, V_j, \hat b_j)$. Writing $\cdot$ for $\hat b_j, V_j, \hat\pi$, the posterior mean and variance are
$$E(b_j \mid \cdot) = \sum_p \tilde\pi_{jp}\tilde\mu_{jp}, \qquad \mathrm{Var}(b_{jr} \mid \cdot) = \sum_p \tilde\pi_{jp}\bigl(\tilde U_{jp, rr} + \tilde\mu_{jp, r}^2\bigr) - \Bigl(\sum_p \tilde\pi_{jp}\tilde\mu_{jp, r}\Bigr)^2, \tag{8}$$
where $\tilde U_{jp, rr}$ is the $(r, r)$ entry of $\tilde U_{jp}$ and $\tilde\mu_{jp, r}$ is the $r$-th entry of $\tilde\mu_{jp}$.

## Proof sketch

Equations (6)–(7) are the normal–normal conjugate update: the posterior precision is the sum of prior and data precisions, and the mean is the data precision-weighted estimate. Mixing over components with responsibilities $\tilde\pi_{jp}$ (Bayes' rule using the marginal $p(\hat b_j) = \sum_p \hat\pi_p N_R(\hat b_j; 0, \Sigma_p + V_j)$ of the mash model) gives the mixture posterior, and (8) is the law of total variance. Shrinkage borrows strength across conditions through the learned $U_k$. An effect seen strongly in a few conditions has its estimates in correlated conditions pulled toward the shared pattern rather than toward zero.

## Depends on

- [The mash mixture prior and its marginal likelihood](mash-mixture-prior-and-marginal-likelihood.md)
- [Multivariate Gaussian density function](../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-pdfreal.md)

## Proof depends on

- [The mash mixture prior and its marginal likelihood](mash-mixture-prior-and-marginal-likelihood.md)
- [Multivariate Gaussian density function](../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-pdfreal.md)

## Sources

- S. M. Urbut, G. Wang, P. Carbonetto and M. Stephens, "Flexible statistical methods for estimating and testing effects in genomic studies with multiple conditions", Nature Genetics 51 (2019), 187–195 (online 2018), Online Methods, "Posterior calculations", Equations (6)–(8), <https://doi.org/10.1038/s41588-018-0268-8>, PMCID PMC6309609.

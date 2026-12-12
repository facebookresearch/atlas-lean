# Generalized IVW estimate for correlated variants

In Mendelian randomization with summarized data, the ordinary inverse-variance-weighted estimate assumes that the variants are uncorrelated. This page gives the estimate of the causal effect of a risk factor on an outcome, with its standard error, when the variants are correlated and their correlations are known.

Let $\hat\beta_X=(\hat\beta_{X1},\dots,\hat\beta_{XK})^\top$ and $\hat\beta_Y=(\hat\beta_{Y1},\dots,\hat\beta_{YK})^\top$ in $\mathbb{R}^K$ be the summarized associations of $K$ variants with a risk factor and an outcome. Let $\sigma_{Yk}>0$ be the standard error of $\hat\beta_{Yk}$, the outcome standard error, and let $\rho = (\rho_{k_1k_2})$ be the correlation matrix of the variants (symmetric, positive semidefinite, $\rho_{kk} = 1$). Put $\Omega_{k_1k_2}=\sigma_{Yk_1}\sigma_{Yk_2}\rho_{k_1k_2}$ and assume $\Omega$ is invertible and $\hat\beta_X\ne0$. The ordinary inverse-variance-weighted estimator is $\hat\beta_{SSt}=\sum_k\hat\beta_{Xk}\hat\beta_{Yk}\sigma_{Yk}^{-2}\big/\sum_k\hat\beta_{Xk}^2\sigma_{Yk}^{-2}$.

**Definition.** The generalized weighted linear regression of $\hat\beta_Y$ on $\hat\beta_X$ through the origin gives
$$\hat\beta_{SSc}=\bigl(\hat\beta_X^\top\Omega^{-1}\hat\beta_X\bigr)^{-1}\hat\beta_X^\top\Omega^{-1}\hat\beta_Y,\qquad \operatorname{se}(\hat\beta_{SSc})=\bigl(\hat\beta_X^\top\Omega^{-1}\hat\beta_X\bigr)^{-1/2}.$$
When the variants are uncorrelated ($\Omega$ diagonal), $\hat\beta_{SSc}$ is the ordinary [inverse-variance-weighted estimator](ivw.md).

## Depends on

- [Inverse-variance-weighted estimator](ivw.md)

## Proof depends on

None.

## Expansion

$\hat\beta_{SSc}$ is the generalized least-squares solution of $\hat\beta_Y=\beta\hat\beta_X+e$ with $\operatorname{Var}(e)=\Omega$, treating $\hat\beta_X$ as fixed; its variance is $(\hat\beta_X^\top\Omega^{-1}\hat\beta_X)^{-1}$.

## Sources

- S. Burgess, F. Dudbridge, S. G. Thompson, *Combining information on multiple instrumental variables in Mendelian randomization: comparison of allele score and summarized data methods*, Statistics in Medicine (2016), <https://doi.org/10.1002/sim.6835> (PMCID: PMC4832315). Section 4.2, equations (10) and (11).

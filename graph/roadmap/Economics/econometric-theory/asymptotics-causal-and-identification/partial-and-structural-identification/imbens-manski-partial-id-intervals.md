# Imbens-Manski confidence intervals for partially identified parameters

Imbens and Manski showed that confidence intervals for a partially identified scalar should cover the true parameter rather than the whole identified interval, and constructed intervals whose critical value moves between one-sided and two-sided normal quantiles with the estimated interval length.

**Setting.** A scalar $\theta$ known to lie in $[\theta_l,\theta_u]$ with length $\Delta=\theta_u-\theta_l\ge 0$; estimators satisfy $\sqrt n(\hat\theta_l-\theta_l,\hat\theta_u-\theta_u)\xrightarrow{d}\mathcal N(0,\Sigma)$ with variances $\sigma_l^2,\sigma_u^2>0$, consistently estimated by $\hat\sigma_l,\hat\sigma_u$; $\hat\Delta=\max\{0,\hat\theta_u-\hat\theta_l\}$; $\alpha\in(0,1/2)$.

**Theorem (Imbens and Manski 2004).** Let $\bar C_n$ solve

$$
\Phi\Big(\bar C_n+\frac{\sqrt n\,\hat\Delta}{\max(\hat\sigma_l,\hat\sigma_u)}\Big)-\Phi(-\bar C_n)=1-\alpha,
$$

and set $CI_\alpha=[\hat\theta_l-\bar C_n\hat\sigma_l/\sqrt n,\ \hat\theta_u+\bar C_n\hat\sigma_u/\sqrt n]$. Then $\liminf_n\Pr(\theta\in CI_\alpha)\ge 1-\alpha$ for every $\theta\in[\theta_l,\theta_u]$. The critical value lies between the one-sided quantile $z_{1-\alpha}$, approached when $\sqrt n\hat\Delta$ is large, and the two-sided $z_{1-\alpha/2}$ at $\hat\Delta=0$. Coverage is uniform over interval lengths, including $\Delta$ near zero, if the normal approximation is uniform, the variances are bounded away from zero and infinity, and $\hat\Delta$ satisfies a uniform superefficiency condition at $\Delta=0$; Stoye (2009) shows this condition is restrictive and gives intervals valid without it.

## Expansion

- Show pointwise coverage for interior points, where coverage tends to one, and for endpoints, where one-sided coverage $1-\alpha$ binds when $\Delta>0$.
- Verify existence and monotonicity in $\hat\Delta$ of the solution $\bar C_n$.
- Establish uniform coverage over drifting interval lengths under the superefficiency condition.

## Depends on

- [Identified set and sharpness](identified-set-and-sharp-bounds.md)

## Proof depends on

None.

## Sources

- [G. W. Imbens and C. F. Manski, Confidence Intervals for Partially Identified Parameters, Econometrica 72 (2004), 1845-1857](https://doi.org/10.1111/j.1468-0262.2004.00555.x)
- J. Stoye, More on confidence intervals for partially identified parameters, Econometrica 77(4) (2009); cited without a link.

# Owen empirical likelihood Wilks theorem

The empirical likelihood ratio for a mean, maximized over multinomial weights on the observed sample, obeys a Wilks theorem: minus twice its logarithm is asymptotically chi-square, so empirical likelihood regions need no variance estimate.

**Setting.** Let $X_1,\dots,X_n$ be i.i.d. in $\mathbb R^d$ with mean $\mu_0$ and finite positive definite covariance. The empirical likelihood ratio is

$$
\mathcal R_n(\mu)=\max\Bigl\{\prod_{i=1}^n nw_i:\ w_i\ge0,\ \sum_{i=1}^nw_i=1,\ \sum_{i=1}^nw_iX_i=\mu\Bigr\},
$$

with $\mathcal R_n(\mu)=0$ when $\mu$ is outside the convex hull of the sample.

**Theorem (Owen 1988; vector case Owen 1990).** As $n\to\infty$,

$$
-2\log\mathcal R_n(\mu_0)\xrightarrow{d}\chi^2_d .
$$

Hence $\{\mu:-2\log\mathcal R_n(\mu)\le\chi^2_{d,1-\alpha}\}$ has asymptotic coverage $1-\alpha$.

**Remark.** When $\mu$ is interior to the convex hull, $-2\log\mathcal R_n(\mu)=2\sum_i\log(1+\lambda'(X_i-\mu))$ with $\lambda$ solving $\sum_i(X_i-\mu)/(1+\lambda'(X_i-\mu))=0$; this is the empirical likelihood member of the GEL family with $g(x,\mu)=x-\mu$.

## Depends on

- [Generalized empirical likelihood (GEL) estimator](generalized-empirical-likelihood-estimator.md)

## Proof depends on

None.

## Sources

- A. B. Owen (1988). [Empirical likelihood ratio confidence intervals for a single functional](https://doi.org/10.1093/biomet/75.2.237). *Biometrika* 75, 237–249.
- A. B. Owen (1990). Empirical Likelihood Ratio Confidence Regions. *The Annals of Statistics* 18(1), 90–120 (vector mean).

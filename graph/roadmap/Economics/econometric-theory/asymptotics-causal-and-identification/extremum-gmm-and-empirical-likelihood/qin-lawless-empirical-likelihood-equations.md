# Qin-Lawless empirical likelihood for overidentified estimating equations

With more estimating equations than parameters, the maximum empirical likelihood estimator is root-n normal with the efficient GMM variance, and profile empirical likelihood ratios for the parameter and for the overidentifying restrictions are asymptotically chi-square.

**Setting.** Let $Z_1,\dots,Z_n$ be i.i.d., $g:\mathcal Z\times\Theta\to\mathbb R^r$ with $\Theta\subseteq\mathbb R^p$, $p\le r$, and $E[g(Z,\theta_0)]=0$. The profile empirical log-likelihood ratio is

$$
\ell_E(\theta)=\sup\Bigl\{\sum_{i=1}^n\log(nw_i):\ w_i\ge0,\ \sum_iw_i=1,\ \sum_iw_ig(Z_i,\theta)=0\Bigr\}.
$$

**Theorem (Qin and Lawless 1994).** Assume $\theta_0$ is interior to $\Theta$ and $\Omega=E[g(Z,\theta_0)g(Z,\theta_0)']$ is positive definite; in a neighborhood of $\theta_0$, $\partial g/\partial\theta'$ and $\partial^2g/\partial\theta\partial\theta'$ are continuous and $\|\partial g/\partial\theta'\|$, $\|\partial^2g/\partial\theta\partial\theta'\|$ and $\|g\|^3$ are bounded by an integrable function; and $G=E[\partial g(Z,\theta_0)/\partial\theta']$ has full column rank $p$. Then with probability tending to one $\ell_E$ has a local maximizer $\hat\theta$ in $\{\|\theta-\theta_0\|\le n^{-1/3}\}$, and

$$
\sqrt n(\hat\theta-\theta_0)\xrightarrow{d}N\bigl(0,(G'\Omega^{-1}G)^{-1}\bigr).
$$

Moreover $2[\ell_E(\hat\theta)-\ell_E(\theta_0)]\xrightarrow{d}\chi^2_p$, and $-2\ell_E(\hat\theta)\xrightarrow{d}\chi^2_{r-p}$ when $r>p$.

## Depends on

- [Generalized empirical likelihood (GEL) estimator](generalized-empirical-likelihood-estimator.md)

## Proof depends on

- [Owen empirical likelihood Wilks theorem](owen-empirical-likelihood-wilks.md)
- [Hansen optimal GMM weighting matrix and asymptotic efficiency bound](../../gmm-and-moment-conditions/hansen-optimal-weighting-and-efficiency-bound.md)

## Sources

- J. Qin, J. Lawless (1994). [Empirical Likelihood and General Estimating Equations](https://doi.org/10.1214/aos/1176325370). *The Annals of Statistics* 22, 300-325.

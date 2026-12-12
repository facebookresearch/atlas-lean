# First-order equivalence of GEL estimators with efficient GMM

Every generalized empirical likelihood estimator, including empirical likelihood, exponential tilting and continuous-updating GMM, has the same first-order asymptotic distribution as efficient two-step GMM, and its criterion-based statistics test overidentifying restrictions.

**Setting.** Let $\hat\theta$ and $\hat\lambda$ be a GEL estimator and its multiplier with i.i.d. data. Assume $\Theta$ compact, $\theta_0$ interior and the unique solution of $E[g(Z,\theta)]=0$, $E[\sup_{\theta\in\Theta}\|g(Z,\theta)\|^\alpha]<\infty$ for some $\alpha>2$, $g$ continuous in $\theta$ and continuously differentiable near $\theta_0$ with dominated derivative, $\Omega=E[g(Z,\theta_0)g(Z,\theta_0)']$ positive definite and $G=E[\partial g(Z,\theta_0)/\partial\theta']$ of full column rank $p\le m$.

**Theorem (Smith 1997; Newey and Smith 2004).** $\hat\theta\xrightarrow{p}\theta_0$, $\hat\lambda\xrightarrow{p}0$, and

$$
\sqrt n\begin{pmatrix}\hat\theta-\theta_0\\ \hat\lambda\end{pmatrix}\xrightarrow{d}N\left(0,\begin{pmatrix}\Sigma&0\\ 0&P\end{pmatrix}\right),\qquad \Sigma=(G'\Omega^{-1}G)^{-1},\quad P=\Omega^{-1}-\Omega^{-1}G\Sigma G'\Omega^{-1}.
$$

Thus $\Sigma$ equals the variance of efficient two-step GMM. With $\hat g=n^{-1}\sum_ig(Z_i,\hat\theta)$ and $\hat\Omega$ consistent for $\Omega$, each of $2n\hat P_n(\hat\theta,\hat\lambda)$, $n\hat\lambda'\hat\Omega\hat\lambda$ and $n\hat g'\hat\Omega^{-1}\hat g$ converges in distribution to $\chi^2_{m-p}$ when $m>p$.

## Depends on

- [Generalized empirical likelihood (GEL) estimator](generalized-empirical-likelihood-estimator.md)

## Proof depends on

- [Consistency of extremum estimators under uniform convergence](extremum-estimator-consistency.md)
- [Hansen optimal GMM weighting matrix and asymptotic efficiency bound](../../gmm-and-moment-conditions/hansen-optimal-weighting-and-efficiency-bound.md)

## Sources

- R. J. Smith (1997). [Alternative Semi‐parametric Likelihood Approaches to Generalised Method of Moments Estimation](https://doi.org/10.1111/j.0013-0133.1997.174.x). *The Economic Journal* 107, 503-519.
- W. K. Newey, R. J. Smith (2004). [Higher Order Properties of Gmm and Generalized Empirical Likelihood Estimators](https://doi.org/10.1111/j.1468-0262.2004.00482.x). *Econometrica* 72, 219-255.

# White quasi-maximum likelihood under misspecification

When the likelihood is misspecified, the quasi-maximum likelihood estimator converges to the parameter closest to the truth in Kullback–Leibler divergence and is asymptotically normal with a sandwich covariance that collapses to the inverse information under correct specification.

**Setting.** Let $Z_1,Z_2,\dots$ be i.i.d. with density $g$ with respect to a $\sigma$-finite measure on $\mathbb R^d$, and let $\{f(\cdot,\theta):\theta\in\Theta\}$ be a parametric family of densities with $\Theta\subset\mathbb R^p$ compact, not necessarily containing $g$. The quasi-MLE $\hat\theta_n$ maximizes $n^{-1}\sum_{i=1}^n\log f(Z_i,\theta)$, and $I(\theta)=E_g[\log g(Z)-\log f(Z,\theta)]$ is the Kullback–Leibler information criterion.

**Theorem (White 1982).** Assume $E_g|\log g(Z)|<\infty$, $\log f(z,\theta)$ is continuous in $\theta$ and dominated by an integrable function, and $I$ has a unique minimizer $\theta_*$. Then $\hat\theta_n\to\theta_*$ almost surely. If moreover $\theta_*$ is interior, $\log f$ is twice continuously differentiable in $\theta$ with first and second derivatives and products of first derivatives dominated by integrable functions,

$$
A=E_g\bigl[\nabla^2_{\theta\theta}\log f(Z,\theta_*)\bigr],\qquad B=E_g\bigl[\nabla_\theta\log f(Z,\theta_*)\nabla_\theta\log f(Z,\theta_*)'\bigr],
$$

$A$ is nonsingular and $B$ is positive definite, then

$$
\sqrt n(\hat\theta_n-\theta_*)\xrightarrow{d}N\bigl(0,A^{-1}BA^{-1}\bigr),
$$

and the sample analogues of $A$ and $B$ at $\hat\theta_n$ estimate the sandwich consistently. If $g=f(\cdot,\theta_0)$ for some $\theta_0$ and differentiation under the integral is permitted, then $\theta_*=\theta_0$ and $A=-B$, so the variance is $B^{-1}$.

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)

## Proof depends on

- [Consistency of extremum estimators under uniform convergence](extremum-estimator-consistency.md)
- [Asymptotic normality of smooth extremum estimators](extremum-estimator-asymptotic-normality.md)

## Sources

- H. White (1982). [Maximum Likelihood Estimation of Misspecified Models](https://doi.org/10.2307/1912526). *Econometrica* 50, 1.

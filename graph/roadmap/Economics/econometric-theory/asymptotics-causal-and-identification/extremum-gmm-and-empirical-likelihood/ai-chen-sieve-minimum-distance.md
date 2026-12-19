# Ai-Chen efficiency of sieve minimum distance for conditional moments

For conditional moment restrictions containing unknown functions, the optimally weighted sieve minimum distance estimator of the finite-dimensional parameter is root-n normal and attains the semiparametric efficiency bound, while the unknown function converges at a nonparametric rate.

**Setting.** Let $(Y_i,X_i)$ be i.i.d. and $E[\rho(Z,\theta_0,h_0(\cdot))\mid X]=0$ with $\rho\in\mathbb R^{d_\rho}$, $\theta_0\in\Theta\subset\mathbb R^{d_\theta}$ compact and $h_0$ in a function space $\mathcal H$. Write $\alpha=(\theta,h)$, $m(X,\alpha)=E[\rho(Z,\alpha)\mid X]$ and $\Sigma_0(X)=\operatorname{Var}[\rho(Z,\alpha_0)\mid X]$, positive definite. Let $\mathcal H_n$ be sieves, $\hat m(X,\alpha)$ a series least-squares estimator of $m$, and $\hat\Sigma(X)$ uniformly consistent for $\Sigma_0(X)$. The estimator is

$$
\hat\alpha_n=\arg\min_{\alpha\in\Theta\times\mathcal H_n}\frac1n\sum_{i=1}^n\hat m(X_i,\alpha)'\hat\Sigma(X_i)^{-1}\hat m(X_i,\alpha).
$$

For directions $w$ in the closed linear span of $\mathcal H-h_0$ define $D_w(X)=\partial m(X,\alpha_0)/\partial\theta'-\partial m(X,\alpha_0)/\partial h[w]$ (columnwise), and let $w^*$ minimize $E[D_w(X)'\Sigma_0(X)^{-1}D_w(X)]$.

**Theorem (Ai and Chen 2003).** Under identification of $\alpha_0$, sieve approximation, pathwise differentiability of $m$, stochastic equicontinuity and smoothness conditions ensuring $\|\hat h-h_0\|=o_p(n^{-1/4})$ in the relevant norm, if

$$
V_0=E\bigl[D_{w^*}(X)'\Sigma_0(X)^{-1}D_{w^*}(X)\bigr]
$$

is positive definite, then $\sqrt n(\hat\theta_n-\theta_0)\xrightarrow{d}N(0,V_0^{-1})$, and $V_0^{-1}$ is the semiparametric efficiency bound for $\theta_0$.

## Expansion

- Prove consistency of $\hat\alpha_n$ in a strong norm by a sieve extremum argument with the series first stage.
- Establish the $o_p(n^{-1/4})$ convergence rate of $\hat h$ in the Fisher-type norm induced by the criterion.
- Linearize the criterion around $\alpha_0$ along the least favorable direction $w^*$ to obtain an asymptotically linear representation of $\hat\theta_n$.
- Compute the efficiency bound by a projection argument and show that it equals $V_0^{-1}$.

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)

## Proof depends on

- [Consistency of sieve extremum estimators](sieve-extremum-consistency.md)

## Sources

- C. Ai, X. Chen (2003). [Efficient Estimation of Models with Conditional Moment Restrictions Containing Unknown Functions](https://doi.org/10.1111/1468-0262.00470). *Econometrica* 71, 1795-1843.

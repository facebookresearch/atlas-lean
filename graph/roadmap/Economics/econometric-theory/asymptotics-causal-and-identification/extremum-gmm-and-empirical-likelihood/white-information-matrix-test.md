# White information matrix test

Under correct specification the expected Hessian and the expected outer product of scores cancel. The information matrix test measures their sample sum at the MLE and is asymptotically chi-square, detecting misspecifications that break this equality.

**Setting.** In the setting of quasi-maximum likelihood, let $d(z,\theta)\in\mathbb R^s$ collect $s\le p(p+1)/2$ distinct elements of $\nabla^2_{\theta\theta}\log f(z,\theta)+\nabla_\theta\log f(z,\theta)\nabla_\theta\log f(z,\theta)'$, and let $\hat D_n=n^{-1}\sum_{i=1}^nd(Z_i,\hat\theta_n)$. Write $s_0=\nabla_\theta\log f(Z,\theta_0)$, $d_0=d(Z,\theta_0)$, $\nabla D_0=E[\nabla_\theta d(Z,\theta_0)]$ and $A_0=E[\nabla^2_{\theta\theta}\log f(Z,\theta_0)]$.

**Theorem (White 1982).** Suppose $g=f(\cdot,\theta_0)$, the quasi-MLE regularity conditions hold, $A_0$ is nonsingular, twice differentiating the density normalization under the integral is valid near $\theta_0$, $E\|d_0\|^2<\infty$, and $d$ is continuously differentiable in $\theta$ near $\theta_0$ with integrably dominated derivatives. Then $\sqrt n\,\hat D_n\xrightarrow{d}N(0,V_0)$ with

$$
V_0=E\bigl[(d_0-\nabla D_0A_0^{-1}s_0)(d_0-\nabla D_0A_0^{-1}s_0)'\bigr].
$$

If $V_0$ is nonsingular and $\hat V_n\xrightarrow{p}V_0$, then

$$
\mathcal I_n=n\,\hat D_n'\hat V_n^{-1}\hat D_n\xrightarrow{d}\chi^2_s .
$$

If the model is misspecified with $E[d(Z,\theta_*)]\ne0$ at the pseudo-true value, then $\mathcal I_n\to\infty$ in probability.

## Depends on

- [White quasi-maximum likelihood under misspecification](white-quasi-mle-misspecification.md)

## Proof depends on

- [White quasi-maximum likelihood under misspecification](white-quasi-mle-misspecification.md)

## Sources

- H. White (1982). [Maximum Likelihood Estimation of Misspecified Models](https://doi.org/10.2307/1912526). *Econometrica* 50, 1.

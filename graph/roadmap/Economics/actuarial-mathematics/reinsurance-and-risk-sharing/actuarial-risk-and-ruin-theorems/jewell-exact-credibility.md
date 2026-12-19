# Jewell: credibility is exact Bayesian for exponential families

If claims given the risk parameter follow a linear exponential family and the prior is its natural conjugate vanishing at the boundary, the Bayesian premium is linear in the data and equals the credibility premium.

**Setting.** Given $\Theta=\theta$, claims $X_1,\dots,X_n$ are i.i.d. with density $f(x\mid\theta)=a(x)e^{\theta x}/c(\theta)$ with respect to a $\sigma$-finite measure, for $\theta$ in an open interval $(\theta_0,\theta_1)$ where $c$ is finite and differentiable; then $\mu(\theta)=E[X\mid\theta]=c'(\theta)/c(\theta)$. The prior has density proportional to $c(\theta)^{-n_0}e^{\theta x_0}$ on $(\theta_0,\theta_1)$ with $n_0>0$, is normalizable, and satisfies

$$
\lim_{\theta\to\theta_0^+}c(\theta)^{-n_0}e^{\theta x_0}=\lim_{\theta\to\theta_1^-}c(\theta)^{-n_0}e^{\theta x_0}=0.
$$

**Theorem (Jewell 1974).** With $\overline{X}=n^{-1}\sum_{j=1}^n X_j$,

$$
E[\mu(\Theta)\mid X_1,\dots,X_n]=\frac{x_0+n\overline{X}}{n_0+n}=Z\,\overline{X}+(1-Z)\frac{x_0}{n_0},\qquad Z=\frac{n}{n+n_0}.
$$

If the mixed claims are square integrable and $a=\operatorname{Var}(\mu(\Theta))>0$, the affine Bayes premium coincides with the mean-square linear credibility premium, with collective mean $m=x_0/n_0$ and credibility constant $s^2/a=n_0$. For the posterior-mean identity impose vanishing posterior boundary terms and integrability of the posterior mean, as in the integration-by-parts argument.

## Depends on

- [Linear credibility premium](credibility-premium.md)

## Proof depends on

None.

## Sources

- [W. S. Jewell, Credible Means are exact Bayesian for Exponential Families, ASTIN Bulletin 8 (1974) 77–90](https://doi.org/10.1017/s0515036100009193)

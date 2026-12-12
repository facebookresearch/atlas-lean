# Fearnhead-Prangle theorem: the posterior mean is the optimal ABC summary statistic

Under quadratic loss, the posterior mean is the summary statistic that makes approximate Bayesian computation's posterior mean optimal as the tolerance shrinks, and noisy ABC yields calibrated posteriors at any tolerance.

**Theorem (Fearnhead–Prangle).** Let $\theta\in\mathbb{R}^p$ have prior $\pi$ with $E\|\theta\|^2<\infty$, let $y\sim p(\cdot\mid\theta)$, and let $S(y)\in\mathbb{R}^k$ be a summary statistic whose conditional law given $\theta$ has a density $f_S(\cdot\mid\theta)$. Noisy ABC with a symmetric probability density $K$ on $\mathbb{R}^k$ and bandwidth $h>0$ reports $s_{\mathrm{obs}}=S(y_{\mathrm{obs}})+hx$ with $x\sim K$ independent, and targets $\pi_{\mathrm{ABC}}(\theta\mid s_{\mathrm{obs}})\propto\pi(\theta)\,\ell_h(s_{\mathrm{obs}}\mid\theta)$, where $\ell_h(s\mid\theta)=\int h^{-k}K((s-u)/h)f_S(u\mid\theta)\,du$ is the density of $S(y)+hx$ given $\theta$.

1. (Calibration) $\pi_{\mathrm{ABC}}(\cdot\mid s_{\mathrm{obs}})$ is the exact posterior of $\theta$ given the perturbed summary $S(y)+hx$; hence for every measurable $A$, with $Q=\pi_{\mathrm{ABC}}(A\mid S(y)+hx)$, $E[\mathbf{1}_A(\theta)\mid Q]=Q$ almost surely under the joint law of $(\theta,y,x)$.
2. (Likelihood consistency) For a true parameter $\theta_0$, if $E_{\theta_0}|\log\ell_h(S(y)+hx\mid\theta)|<\infty$ for all $\theta$, then $\theta\mapsto E_{\theta_0}[\log\ell_h(S(y)+hx\mid\theta)]$ is maximized at $\theta=\theta_0$, uniquely when $\ell_h(\cdot\mid\theta)\ne\ell_h(\cdot\mid\theta_0)$ for $\theta\ne\theta_0$.
3. (Optimal summary) For positive definite $A$ and loss $(\theta-\hat\theta)^\top A(\theta-\hat\theta)$, the minimal posterior expected loss given $y_{\mathrm{obs}}$ is $\mathrm{tr}(A\Sigma)$ with $\Sigma$ the posterior covariance, attained by $E[\theta\mid y_{\mathrm{obs}}]$. Let $S(y)=E[\theta\mid y]$, let $K$ be bounded with compact support, and let $f_S(s)=\int f_S(s\mid\theta)\pi(d\theta)$ and $N(s)=\int\theta f_S(s\mid\theta)\pi(d\theta)$. If $s=S(y_{\mathrm{obs}})$ is a Lebesgue point of both $N$ and $f_S$ with $f_S(s)>0$, then for every fixed $x$, $E_{\mathrm{ABC}}[\theta\mid s+hx]\to N(s)/f_S(s)=E[\theta\mid S(y)=s]=E[\theta\mid y_{\mathrm{obs}}]$ as $h\to0$, so the ABC posterior mean attains the minimal loss in the limit.

The kernel must be a normalized symmetric density so that the added noise has law $K$; calibration is a statement about the random quantity $Q$, not about conditional probabilities at fixed values of a continuous statistic.

## Expansion

Part 1 holds because noisy ABC is exact Bayesian inference for the perturbed observation model $S(y)+hx$ with $x\sim K$; calibration is the defining property of a posterior under its own model, applied to the random quantity $Q$. Part 2 is Gibbs' inequality: $E_{\theta_0}[\log\ell_h(\cdot\mid\theta_0)-\log\ell_h(\cdot\mid\theta)]$ is the Kullback–Leibler divergence between the laws of the noisy summary under $\theta_0$ and $\theta$, which is nonnegative and zero only when they coincide. For part 3, decompose the quadratic risk of an estimator into the Bayes risk $\mathrm{tr}(A\Sigma)$ plus the expected weighted squared distance to $E[\theta\mid y]$. Write $E_{\mathrm{ABC}}[\theta\mid s+hx]=\int K(x-u)N(s+hu)\,du\big/\int K(x-u)f_S(s+hu)\,du$ by the substitution $u=(s'-s)/h$, bound $|\int K(x-u)(N(s+hu)-N(s))\,du|\le\|K\|_\infty\int_{\|u\|\le R+\|x\|}|N(s+hu)-N(s)|\,du$ for $K$ supported in the ball of radius $R$, which tends to zero at a Lebesgue point, do the same for $f_S$, and use $E[\theta\mid S(y)]=E[E[\theta\mid y]\mid S(y)]=S(y)$ when $S(y)=E[\theta\mid y]$.

## Depends on

- [Rejection ABC returns the tolerance-conditioned posterior](../../rejection-sampling/abc-rejection-target-law-and-zero-tolerance-disc.md)

## Proof depends on

- [Rejection ABC returns the tolerance-conditioned posterior](../../rejection-sampling/abc-rejection-target-law-and-zero-tolerance-disc.md)
- [Bayes posterior](../../bayes-rule/bayes-posterior.md)

## Sources

- P. Fearnhead and D. Prangle, *Constructing summary statistics for approximate Bayesian computation: semi-automatic approximate Bayesian computation*, Journal of the Royal Statistical Society Series B 74(3) (2012), 419–474, <https://doi.org/10.1111/j.1467-9868.2011.01010.x>.

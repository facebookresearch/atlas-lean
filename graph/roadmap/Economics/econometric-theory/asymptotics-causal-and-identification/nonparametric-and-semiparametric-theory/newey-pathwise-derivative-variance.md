# Newey pathwise-derivative formula for semiparametric variances

The asymptotic variance of a two-step estimator with a nonparametric first step equals that of the moment function plus an adjustment term read off from the pathwise derivative of the moment in the first step, whatever nonparametric estimator is used.

**Setting.** Let $z_i$ be i.i.d. with law $F_0$, and let $\theta_0\in\mathbb{R}^p$ solve $E[m(z,\theta_0,h_0)]=0$, where $h_0=h(F_0)$ is a function estimated nonparametrically by $\hat h$, and $\hat\theta$ solves $n^{-1}\sum_im(z_i,\hat\theta,\hat h)=0$. Let $M=\partial_\theta E[m(z,\theta,h_0)]\vert_{\theta_0}$ be nonsingular. For regular parametric submodels $F_\gamma$ with $F_{\gamma_0}=F_0$ and score $S(z)$, assume there is $\alpha(z)$ with $E[\alpha]=0$, $E\lVert\alpha\rVert^2<\infty$ and

$$
\partial_\gamma E[m(z,\theta_0,h(F_\gamma))]\big\vert_{\gamma=\gamma_0}=E[\alpha(z)S(z)]
$$

for all such submodels.

**Theorem (Newey 1994).** Take the derivative of the nuisance term with the outer expectation fixed at $F_0$. If the model's scores span a dense subspace of $L^2_0(F_0)$ and $\hat\theta$ is asymptotically linear and regular, its influence function is $\psi(z)=-M^{-1}\{m(z,\theta_0,h_0)+\alpha(z)\}$, so

$$
\sqrt{n}(\hat\theta-\theta_0)\xrightarrow{d}N\big(0,M^{-1}E[(m+\alpha)(m+\alpha)^\top](M^{-1})^\top\big),
$$

and this variance does not depend on which nonparametric estimator of $h_0$ is used.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Differentiate the identity $E_\gamma[m(z,\theta(F_\gamma),h(F_\gamma))]=0$ along each regular path.
- Express the derivative of $\theta(F_\gamma)$ as $E[\psi S]$ with $\psi=-M^{-1}(m+\alpha)$.
- Use that a regular asymptotically linear estimator has influence function equal to the pathwise derivative representer, which is unique in the model's tangent space.

## Sources

- W. K. Newey (1994), [The Asymptotic Variance of Semiparametric Estimators](https://doi.org/10.2307/2951752), Econometrica 62(6), 1349-1382.

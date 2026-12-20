# Chamberlain conditional logit for fixed-effects binary panels

In the fixed-effects panel logit model the number of successes per unit is sufficient for the individual effect, so the likelihood conditional on it is free of the effects and its maximizer is a consistent, asymptotically normal estimator for short panels.

**Setting.** Binary $y_{it}\in\{0,1\}$, regressors $x_{it}\in\mathbb{R}^K$, $t=1,\dots,T$ with $T\ge 2$ fixed, units independent and identically distributed, $N\to\infty$. Given $(x_i,\alpha_i)$ the $y_{it}$ are independent with $\Pr(y_{it}=1\mid x_i,\alpha_i)=\Lambda(x_{it}'\beta+\alpha_i)$, $\Lambda(v)=e^v/(1+e^v)$; the law of $\alpha_i$ given $x_i$ is unrestricted. Let $B_c=\{d\in\{0,1\}^T:\sum_td_t=c\}$.

**Theorem (Chamberlain 1980).** For every $c\in\{0,\dots,T\}$ and $y\in B_c$,

$$
\Pr\Big(y_i=y\ \Big|\ x_i,\alpha_i,\sum_ty_{it}=c\Big)=\frac{\exp\big(\sum_ty_tx_{it}'\beta\big)}{\sum_{d\in B_c}\exp\big(\sum_td_tx_{it}'\beta\big)},
$$

which does not depend on $\alpha_i$. If the conditional information matrix, the expected negative Hessian of the conditional log likelihood, is positive definite, the conditional MLE of $\beta$ is consistent and $\sqrt N$-asymptotically normal with variance equal to the inverse of that matrix. Units with $c\in\{0,T\}$ contribute nothing.

## Expansion

- Compute the joint probability of $y_i$ and show $\alpha_i$ enters only through $\sum_ty_{it}$.
- Show the conditional log likelihood is concave and its expectation is uniquely maximized at $\beta$ under positive definite information.
- Apply consistency and asymptotic normality of extremum estimators, following the general conditional MLE theory of Andersen.

## Depends on

None.

## Proof depends on

- [Extremum estimator consistency](../extremum-gmm-and-empirical-likelihood/extremum-estimator-consistency.md)
- [Extremum estimator asymptotic normality](../extremum-gmm-and-empirical-likelihood/extremum-estimator-asymptotic-normality.md)

## Sources

- [G. Chamberlain, Analysis of Covariance with Qualitative Data, Review of Economic Studies 47 (1980), 225ff.](https://doi.org/10.2307/2297110)
- [E. B. Andersen, Asymptotic Properties of Conditional Maximum-Likelihood Estimators, Journal of the Royal Statistical Society Series B 32 (1970), 283-301](https://doi.org/10.1111/j.2517-6161.1970.tb00842.x)

# Defensive and safe mixture importance sampling

Mixing the proposal with the nominal density bounds importance weights, so defensive mixtures are never much worse than plain Monte Carlo, and using the positive-weight mixture components as control variates gives variance at most that of the best such component used alone with its share of the sample.

**Theorem (Hesterberg; Owen–Zhou).** Let $\mu=E_p[f(X)]$ for a probability density $p$ and $f$ with $E_p[f^2]<\infty$, and let $q_\alpha=\sum_{j=0}^J\alpha_jq_j$ be a mixture of probability densities with $q_0=p$, $\alpha_j\ge0$, $\sum_j\alpha_j=1$ and $\alpha_0>0$. For $X_1,\dots,X_n$ i.i.d. from $q_\alpha$:

1. $p/q_\alpha\le1/\alpha_0$, and $\hat\mu=n^{-1}\sum_if(X_i)p(X_i)/q_\alpha(X_i)$ satisfies $\mathrm{Var}(\hat\mu)\le\frac1n\bigl(\sigma_p^2/\alpha_0+\mu^2(1/\alpha_0-1)\bigr)$, where $\sigma_p^2=\mathrm{Var}_p(f)$.
2. Let $J_+=\{j:\alpha_j>0\}$, so that $q_j\le q_\alpha/\alpha_j$ for $j\in J_+$. For $\beta\in\mathbb{R}^{J_+}$ let $\hat\mu_\beta=n^{-1}\sum_i\bigl(f(X_i)p(X_i)-\sum_{j\in J_+}\beta_jq_j(X_i)\bigr)/q_\alpha(X_i)+\sum_{j\in J_+}\beta_j$, which is unbiased. Let $j\in J_+$ be a component with $q_j(x)>0$ wherever $f(x)p(x)\ne0$, and with $\sigma_{q_j}^2=\mathrm{Var}_{q_j}(fp/q_j)<\infty$. Then

$$
\min_\beta\mathrm{Var}(\hat\mu_\beta)\le\frac{\sigma_{q_j}^2}{n\,\alpha_j}.
$$

If moreover $E_{q_\alpha}[(fp/q_\alpha)^2]<\infty$ and $\beta$ is estimated by least squares regression of $fp/q_\alpha$ on $(q_j/q_\alpha)_{j\in J_+}$ from the same sample (with any generalized inverse, since these regressors sum to a constant after weighting by $\alpha_j$), the resulting estimator $\hat\mu_{\hat\beta}$ satisfies $\sqrt n(\hat\mu_{\hat\beta}-\mu)\Rightarrow N(0,n\min_\beta\mathrm{Var}(\hat\mu_\beta))$, so its asymptotic variance obeys the same bound.

Components with zero weight cannot serve as control variates: with $q_0=p=\delta_0$, $q_1=\delta_1$, $\alpha_1=0$ and $f=0$, the choice $\beta_1=1$ returns $1$ for $\mu=0$ on every sample. The domination condition on the comparator also cannot be dropped: with $p$ uniform on three points, $f=(1,0,0)$ and $q_1$ a point mass on the third point, $q_1$ has nominal variance zero but is not a valid proposal for $fp$.

## Expansion

Prove the weight bound from $q_\alpha\ge\alpha_0p$, and the variance bound by $E_{q_\alpha}[(fp/q_\alpha)^2]\le\alpha_0^{-1}E_p[f^2]$. For part 2, show that $\sum_j\beta_jq_j/q_\alpha$ has mean $\sum_j\beta_j$ under $q_\alpha$, so each $\hat\mu_\beta$ is unbiased. Choose $\beta$ that turns $\hat\mu_\beta$ into a reweighted version of importance sampling with component $j$, and bound its variance via $q_\alpha\ge\alpha_jq_j$. Analyze the estimated-$\beta$ regression estimator by standard control-variate asymptotics.

## Depends on

- [Variance of importance sampling and the optimal proposal](../../monte-carlo-and-importance-sampling/variance-of-importance-sampling-and-the-optimal-proposal.md)

## Proof depends on

- [Variance of importance sampling and the optimal proposal](../../monte-carlo-and-importance-sampling/variance-of-importance-sampling-and-the-optimal-proposal.md)
- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Sources

- T. Hesterberg, *Weighted average importance sampling and defensive mixture distributions*, Technometrics 37(2) (1995), 185–194, <https://doi.org/10.1080/00401706.1995.10484303>.
- A. Owen and Y. Zhou, *Safe and effective importance sampling*, Journal of the American Statistical Association 95(449) (2000), 135–143, <https://doi.org/10.1080/01621459.2000.10473909>.

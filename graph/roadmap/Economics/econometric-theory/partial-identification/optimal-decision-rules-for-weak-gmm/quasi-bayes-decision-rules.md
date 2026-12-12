# Quasi-Bayes decision rules for GMM

In the [weakly identified GMM setting](weakly-identified-gmm-and-its-gaussian-process-experiment.md), let $g_n(\theta) = n^{-1/2} \sum_{i=1}^n \phi(X_i, \theta)$, let $\hat\Sigma_n(\theta)$ be an estimator of $\Sigma(\theta, \theta)$, nonsingular for every $\theta$, and let $Q_n(\theta) = g_n(\theta)' \hat\Sigma_n(\theta)^{-1} g_n(\theta)$ be the continuously updating GMM objective. For a prior $\pi$ on $\Theta$ with $0 < \int_\Theta \pi(\theta) e^{-Q_n(\theta)/2}\, d\theta < \infty$, the *quasi-posterior* is

$$
\pi(\tilde\Theta \mid g_n) = \frac{\int_{\tilde\Theta} \pi(\theta) \exp\{-\tfrac12 Q_n(\theta)\}\, d\theta}{\int_\Theta \pi(\theta) \exp\{-\tfrac12 Q_n(\theta)\}\, d\theta}
$$

for measurable $\tilde\Theta \subseteq \Theta$, and a *quasi-Bayes decision rule* for loss $L$ is any

$$
s_n(g_n) \in \arg\min_{a \in \mathcal A} \int_\Theta L(a, \theta)\, d\pi(\theta \mid g_n).
$$

In the Gaussian process experiment, the corresponding objects use $g$, $\Sigma$ and $\Theta_0$ in place of $g_n$, $\hat\Sigma_n$ and $\Theta$, with $Q(\theta) = g(\theta)' \Sigma(\theta, \theta)^{-1} g(\theta)$.

For squared-error loss $L(a, \theta) = \|a - \theta\|^2$ the rule is the quasi-posterior mean, and for scalar $\theta$ and the check loss $L(a, \theta) = (\tau - \mathbf 1\{\theta \le a\})(\theta - a)$ it is a $\tau$ quasi-posterior quantile.

## Depends on

- [Weakly identified GMM and its Gaussian process experiment](weakly-identified-gmm-and-its-gaussian-process-experiment.md)

## Proof depends on

None: this page defines objects.

## Sources

- I. Andrews and A. Mikusheva, "Optimal decision rules for weak GMM", *Econometrica* 90(2):715–748, 2022, <https://doi.org/10.3982/ECTA18678>: Section 3.2 (the quasi-likelihood), Section 4.1, equation (9), and Section 5, equation (11).

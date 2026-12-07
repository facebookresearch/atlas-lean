# Unbiased gradient estimation for intractable normalizing constants

Applying coupled unbiased MCMC to the score function $\nabla_\theta \log \tilde\pi_\theta(x)$ of an unnormalized parametric family $\pi_\theta(dx) = Z(\theta)^{-1} \tilde\pi_\theta(x) \lambda(dx)$ yields finite-time unbiased estimators of $\nabla_\theta \log Z(\theta)$.

Let $\{\pi_\theta : \theta \in \Theta\}$ ($\Theta \subseteq \mathbb{R}^p$ open) be a family of probability densities $\pi_\theta(x) = \tilde\pi_\theta(x) / Z(\theta)$ with respect to a $\sigma$-finite reference measure $\lambda$, where $\tilde\pi_\theta(x) > 0$, $Z(\theta) = \int \tilde\pi_\theta(x) \lambda(dx) \in (0, \infty)$, and $\theta \mapsto \tilde\pi_\theta(x)$ is differentiable with a locally integrable dominating function justifying differentiation under the integral sign. Then

$$
\nabla_\theta \log Z(\theta) = \int_{\mathcal{X}} \nabla_\theta \log \tilde\pi_\theta(x) \, \pi_\theta(dx).
$$

Consequently, if $(X_t, Y_{t-1})$ is a lag-$1$ faithful coupling of a $\pi_\theta$-invariant Markov kernel $P_\theta$ satisfying the exact telescoping assumptions for each coordinate of $h_\theta(x) := \nabla_\theta \log \tilde\pi_\theta(x)$, then for every $0 \le k \le m$ the vector estimator $H_{k:m}(X, Y; h_\theta)$ terminates in finite time almost surely and satisfies

$$
\mathbb{E}\bigl[H_{k:m}(X, Y; h_\theta)\bigr] = \nabla_\theta \log Z(\theta),
$$

giving an exact unbiased stochastic gradient for maximum-likelihood or variational optimization of energy-based and undirected graphical models.

## Proof sketch

Dominated differentiation under the integral sign yields $\nabla_\theta Z(\theta) = \int \nabla_\theta \tilde\pi_\theta(x) \lambda(dx) = Z(\theta) \int (\nabla_\theta \log \tilde\pi_\theta(x)) \pi_\theta(dx)$, and dividing by $Z(\theta) > 0$ gives the score identity. Applying the exact telescoping theorem coordinatewise to $h_\theta$ establishes exact unbiasedness and finite variance.

## Depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [The Monte Carlo estimator is unbiased](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-mc-estimate.md)

## Proof depends on

- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Finite moments and variance bounds for coupled unbiased MCMC](finite-moments-and-variance-of-coupled-mcmc.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §5.2, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- J. Heng and P. E. Jacob, *Unbiased Hamiltonian Monte Carlo with couplings*, Biometrika 106(2) (2019), 287–302, §4, [DOI:10.1093/biomet/asy074](https://doi.org/10.1093/biomet/asy074).

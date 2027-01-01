# Identifiability of finite mixtures

A family generates identifiable finite mixtures exactly when it is linearly independent; finite mixtures of Gaussians, exponentials and gamma laws are identifiable, while binomial mixtures are only up to a size limit.

**Theorem (Yakowitz–Spragins; Teicher).** Let $\mathcal F=\{F_\theta:\theta\in\Theta\}$ be a family of distribution functions on $\mathbb R^d$ indexed injectively by $\theta$. Say $\mathcal F$ generates identifiable finite mixtures if $\sum_{i=1}^m\pi_iF_{\theta_i}=\sum_{j=1}^{m'}\pi_j'F_{\theta_j'}$, with distinct $\theta_i$, distinct $\theta_j'$ and positive weights summing to one, implies $m=m'$ and equality of the mixing measures $\sum_i\pi_i\delta_{\theta_i}=\sum_j\pi_j'\delta_{\theta_j'}$. Then:

1. $\mathcal F$ generates identifiable finite mixtures if and only if $\mathcal F$ is linearly independent over $\mathbb R$ as a set of functions;
2. finite mixtures of univariate normal distributions $\{N(\mu,\sigma^2)\}$, of multivariate normals, of exponential distributions and of gamma distributions are identifiable;
3. finite mixtures of $\operatorname{Bin}(N,p)$ with fixed $N$ are identifiable among mixtures with at most $m$ components if and only if $N\ge2m-1$.

## Expansion

Part 1: show that a nontrivial linear relation among finitely many members of $\mathcal F$, whose coefficients sum to zero by the limit at infinity, can be split into positive and negative parts giving two distinct mixtures with the same distribution, and conversely. Part 2 (Teicher): order components by the growth of their real Laplace transforms (moment generating functions) and peel off the dominant component, using that distinct normal or gamma laws have asymptotically distinct transforms; the moduli of the characteristic functions would not separate normal laws with equal variances. Part 3: reduce to moments; binomial mixtures are determined by the first $N$ moments of the mixing measure, and $m$-atomic measures on $[0,1]$ are determined by $2m-1$ moments.

## Depends on

- [Joint distribution of the Bernoulli mixture](../../bayesian-inference-and-sampling/mixture-models/joint.md)

## Proof depends on

- [Joint distribution of the Bernoulli mixture](../../bayesian-inference-and-sampling/mixture-models/joint.md)

## Sources

- H. Teicher, *Identifiability of finite mixtures*, Annals of Mathematical Statistics 34(4) (1963), main theorems (normal, gamma and binomial cases). <https://doi.org/10.1214/aoms/1177703862>
- S. J. Yakowitz and J. D. Spragins, *On the identifiability of finite mixtures*, Annals of Mathematical Statistics 39(1) (1968), main theorem. <https://doi.org/10.1214/aoms/1177698520>

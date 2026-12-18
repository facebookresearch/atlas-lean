# Moitra-Valiant polynomial learnability of Gaussian mixtures

For every fixed number of components, mixtures of arbitrary multivariate Gaussians can be learned to any accuracy after affine normalization, in time and samples polynomial in the dimension and the inverse accuracy, and exponential dependence on the number of components is necessary.

**Theorem (Kalai–Moitra–Valiant; Moitra–Valiant).** Let $F=\sum_{i=1}^kw_iN(\mu_i,\Sigma_i)$ be a mixture of $k$ Gaussians in $\mathbb R^d$. Since the problem is affine invariant, assume $F$ is in isotropic position (mean $0$, covariance $I_d$), which can be approximately arranged from samples. Measure accuracy by a parameter distance $D_p$ between Gaussians that combines $\|\mu-\mu'\|_2$ and $\|\Sigma-\Sigma'\|_F$ (as defined in the source) in this normalization, and assume $w_i\ge\varepsilon$ and $D_{TV}(N(\mu_i,\Sigma_i),N(\mu_j,\Sigma_j))\ge\varepsilon$ for $i\ne j$. Then:

1. for every fixed $k$ there is an algorithm that, given $\operatorname{poly}(d,1/\varepsilon,1/\delta)$ samples, runs in time $\operatorname{poly}(d,1/\varepsilon,1/\delta)$ and with probability at least $1-\delta$ outputs a mixture $\sum_i\hat w_iN(\hat\mu_i,\hat\Sigma_i)$ such that, for some permutation $\pi$, $|w_i-\hat w_{\pi(i)}|\le\varepsilon$ and $D_p(N(\mu_i,\Sigma_i),N(\hat\mu_{\pi(i)},\hat\Sigma_{\pi(i)}))\le\varepsilon$; the degree of the polynomial depends on $k$, and the case $k=2$ is due to Kalai, Moitra and Valiant;
2. separately, as a consequence, mixtures of $k$ Gaussians admit proper density estimation in total variation with polynomially many samples and polynomial time, with no lower bounds on weights or component distances;
3. the dependence on $k$ must be exponential: there are pairs of mixtures of $k$ univariate Gaussians whose parameters differ by at least $1/2$ in parameter distance but whose total variation distance is $e^{-\Omega(k)}$.

## Expansion

Reduce the multivariate problem to univariate ones by projecting onto random directions, where the projected mixture's parameters encode the original ones. For univariate mixtures, prove a polynomial identifiability bound: two mixtures that are far in parameters differ in one of their first $O(k)$ moments by an inverse-polynomial amount, via a deconvolution argument with Hermite polynomials; then match empirical moments by grid search. Recombine univariate estimates across directions to recover means and covariances, handling partially overlapping components hierarchically. The isotropic normalization is what makes absolute parameter accuracy meaningful. The lower bound uses moment-matching mixtures.

## Depends on

- [Identifiability of finite mixtures](identifiability-of-finite-mixtures.md)

## Proof depends on

- [Identifiability of finite mixtures](identifiability-of-finite-mixtures.md)

## Sources

- A. Moitra and G. Valiant, *Settling the polynomial learnability of mixtures of Gaussians*, Proceedings of the 51st Annual IEEE Symposium on Foundations of Computer Science (2010), main theorems. <https://doi.org/10.1109/FOCS.2010.15>
- A. T. Kalai, A. Moitra and G. Valiant, *Efficiently learning mixtures of two Gaussians*, Proceedings of the 42nd ACM Symposium on Theory of Computing (2010), main theorem. <https://doi.org/10.1145/1806689.1806765>

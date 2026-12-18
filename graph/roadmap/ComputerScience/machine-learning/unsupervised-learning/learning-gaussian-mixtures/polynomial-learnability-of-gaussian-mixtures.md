# Settling the polynomial learnability of mixtures of Gaussians

Moitra and Valiant proved that, for any fixed number k of components, a mixture of k Gaussians in n dimensions can be learned to accuracy epsilon in time polynomial in n and one over epsilon, and that the dependence on k must be exponential.

**Theorem (Moitra–Valiant, 2010).** Fix $k \ge 1$. Let $F = \sum_{i=1}^k w_iN(\mu_i, \Sigma_i)$ be a mixture of $k$ Gaussians on $\mathbb{R}^n$ with positive definite $\Sigma_i$, and let $0 < \varepsilon < 1$. Suppose $F$ is $\varepsilon$-statistically learnable in the source's sense: every weight satisfies $w_i \ge \varepsilon$ and every two components satisfy $d_{\mathrm{TV}}(N(\mu_i, \Sigma_i), N(\mu_j, \Sigma_j)) \ge \varepsilon$. There is an algorithm that, given $n$, $\varepsilon$, $\delta \in (0, 1)$ and i.i.d. samples from such an $F$, outputs with probability at least $1 - \delta$ a mixture $\hat F = \sum_{i=1}^k\hat w_iN(\hat\mu_i, \hat\Sigma_i)$ such that, for some permutation $\pi$ of $[k]$, $|w_i - \hat w_{\pi(i)}| \le \varepsilon$ and $d_{\mathrm{TV}}\bigl(N(\mu_i, \Sigma_i), N(\hat\mu_{\pi(i)}, \hat\Sigma_{\pi(i)})\bigr) \le \varepsilon$ for all $i$, using time and samples polynomial in $n$, $1/\varepsilon$ and $\log(1/\delta)$ (the polynomial depending on $k$). Conversely, there are pairs of mixtures of $k$ univariate Gaussians whose parameters are far apart in this sense but which require $\exp(\Omega(k))$ samples to distinguish, so the dependence on $k$ cannot be polynomial.

## Expansion

The algorithm first reduces to the univariate case by projecting on random directions: after bringing the mixture into isotropic position, a random one-dimensional projection keeps components that are statistically separated in $n$ dimensions separated by an inverse-polynomial amount in parameter space, after rescaling by the projected variance of the whole mixture. The core univariate step is a method of moments: the first $4k - 2$ moments of a univariate mixture of $k$ Gaussians determine its parameters robustly, because two mixtures whose parameters (in normalized units) differ noticeably have some moment of order at most $4k - 2$ that differs by an inverse-polynomial amount; this is proved by a deconvolution argument and a bound on the number of zero crossings of a difference of Gaussian mixtures. The multivariate parameters are reassembled from many projections, recursing on clusters of components when some are much closer than others.

Key unstated prerequisites needed before this node is ready for formalization:

- Isotropic position and random projections of Gaussian mixtures preserving normalized parameter separation.
- Robust identifiability of univariate Gaussian mixtures from their first $4k - 2$ moments.
- The zero-crossing bound for differences of univariate Gaussian mixtures.

## Depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Proof depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Sources

- A. Moitra and G. Valiant, "Settling the polynomial learnability of mixtures of Gaussians", Proceedings of the 51st IEEE Symposium on Foundations of Computer Science (FOCS 2010), 93–102, [doi:10.1109/FOCS.2010.15](https://doi.org/10.1109/FOCS.2010.15) (main learning theorem and the exponential lower bound in $k$).

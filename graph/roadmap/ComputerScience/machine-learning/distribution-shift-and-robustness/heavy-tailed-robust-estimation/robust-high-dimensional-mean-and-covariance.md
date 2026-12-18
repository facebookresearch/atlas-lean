# Robust estimation in high dimensions: dimension-independent error

Diakonikolas, Kamath, Kane, Li, Moitra and Stewart gave the first polynomial-time estimators of the mean and covariance of a high-dimensional Gaussian under a constant fraction of adversarial corruptions, with error independent of the dimension.

**Theorem (Diakonikolas–Kamath–Kane–Li–Moitra–Stewart, 2019).** In the strong contamination model, an adversary inspects $N$ i.i.d. samples from a distribution $P$ on $\mathbb{R}^d$ and replaces an arbitrary $\varepsilon$-fraction of them by arbitrary points, for $0 < \varepsilon < \varepsilon_0$ with an absolute constant $\varepsilon_0 > 0$. Let $0 < \tau < 1$.

1. (Mean) If $P = N(\mu, I_d)$, there is an algorithm that, from $N = \mathrm{poly}(d, 1/\varepsilon, \log(1/\tau))$ corrupted samples and in time $\mathrm{poly}(N, d)$, outputs $\hat\mu$ with $\|\hat\mu - \mu\|_2 = O(\varepsilon\sqrt{\log(1/\varepsilon)})$ with probability at least $1 - \tau$.
2. (Covariance) If $P = N(0, \Sigma)$ with $\Sigma$ positive definite, there is an algorithm that, from $N = \mathrm{poly}(d, 1/\varepsilon, \log(1/\tau))$ corrupted samples and in time $\mathrm{poly}(N, d)$, outputs $\hat\Sigma$ with $\|\Sigma^{-1/2}\hat\Sigma\Sigma^{-1/2} - I_d\|_F = O(\varepsilon\log(1/\varepsilon))$ with probability at least $1 - \tau$; in particular $d_{\mathrm{TV}}(N(0, \Sigma), N(0, \hat\Sigma)) = O(\varepsilon\log(1/\varepsilon))$.

## Expansion

Both algorithms are filters. For the mean, compute the empirical covariance of the current sample; if its largest eigenvalue is at most $1 + O(\varepsilon\log(1/\varepsilon))$, the empirical mean is accurate because, on a sufficiently large clean sample, every large subset has mean and covariance close to the truth (stability of the Gaussian sample). Otherwise project on the top eigenvector and remove points whose projections are far in the tail, which removes more corrupted than clean points. For the covariance, apply the same idea to the vectors $x \otimes x$, using that the fourth-moment tensor of a Gaussian is determined by its covariance, after a preliminary rough estimate that brings $\Sigma$ close to the identity.

Key unstated prerequisites needed before this node is ready for formalization:

- The strong contamination model and stability (resilience) of clean Gaussian samples.
- Spectral filtering: when a large top eigenvalue certifies the presence of outliers, and how to remove them.
- The fourth-moment structure of Gaussians used for robust covariance estimation.

## Depends on

- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)

## Proof depends on

- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)
- [Polynomial-time sub-Gaussian multivariate mean estimation via sum-of-squares SDP](hopkins-polynomial-time-sub-gaussian-mean.md)

## Sources

- I. Diakonikolas, G. Kamath, D. M. Kane, J. Li, A. Moitra and A. Stewart, "Robust estimators in high-dimensions without the computational intractability", SIAM Journal on Computing 48(2) (2019), 742–864, [doi:10.1137/17M1126680](https://doi.org/10.1137/17M1126680) (main theorems on robust mean and covariance estimation of Gaussians).

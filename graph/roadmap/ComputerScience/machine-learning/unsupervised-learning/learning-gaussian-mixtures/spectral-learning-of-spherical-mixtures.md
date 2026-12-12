# Spectral algorithm for learning mixtures of distributions

Vempala and Wang gave a spectral algorithm that correctly clusters samples from a mixture of spherical Gaussians whose means are separated by roughly the fourth root of k log n times the standard deviations, with a separation independent of the ambient dimension.

**Theorem (Vempala–Wang, 2004).** Let $F = \sum_{i=1}^k w_iN(\mu_i, \sigma_i^2I_n)$ be a mixture of $k$ spherical Gaussians on $\mathbb{R}^n$ with $1 \le k \le n$ and $w_{\min} = \min_i w_i > 0$, and let $0 < \delta < 1$. The condition $k \le n$ is needed for the projection onto $k$ right singular vectors to be defined; no statement is made here for $k > n$, where the separation hypothesis can still hold (for example two far-apart Gaussians in $\mathbb{R}^1$) but the algorithm as described is undefined. There is an absolute constant $C$ such that if, for all $i \ne j$,

$$
\|\mu_i - \mu_j\|_2 \ge C\max(\sigma_i, \sigma_j)\Bigl(\bigl(k\log\tfrac{n}{w_{\min}\delta}\bigr)^{1/4} + \bigl(\log\tfrac{n}{w_{\min}\delta}\bigr)^{1/2}\Bigr) ,
$$

then the spectral algorithm (project the sample onto the span of the top $k$ right singular vectors of the sample matrix, then cluster by distances in the projection) applied to an i.i.d. sample of the size $N = N(n, k, w_{\min}, \delta)$ prescribed in the source's main theorem, which is polynomial in $n$, $1/w_{\min}$ and $\log(1/\delta)$, so that $\log(N/\delta) = O(\log(n/(w_{\min}\delta)))$, correctly classifies all $N$ sample points according to the components that generated them, with probability at least $1 - \delta$. The guarantee is for this prescribed sample size, whose logarithm is covered by the separation's logarithmic factor through the union bound over sample points (the journal full text could not be opened for this revision, so the explicit polynomial and the constants are not restated or re-certified here); it is not claimed for arbitrarily large $N$ at fixed separation, where exact labeling of every point eventually fails because the components overlap. Consequently the means, variances and weights can be estimated to any desired inverse-polynomial accuracy in polynomial time.

## Expansion

For a spherical mixture, the best rank-$k$ subspace of the second-moment matrix contains the span of the means: the second-moment matrix is $\sum_i w_i(\mu_i\mu_i^{\mathsf T} + \sigma_i^2I)$, whose top-$k$ eigenspace contains $\mathrm{span}\{\mu_i\}$ (if the span has dimension less than $k$, any extension works). With polynomially many samples the empirical top-$k$ subspace is close to it by matrix perturbation bounds. Projecting onto a $k$-dimensional subspace keeps the distances between means while reducing the norm of the Gaussian noise from about $\sigma\sqrt n$ to about $\sigma\sqrt k$; in the projection, points from the same component are within distance about $\sigma\sqrt k$ while different components are separated by more, so a distance-based procedure clusters all points correctly with high probability. The logarithmic factor accounts for the union bound over all $N$ samples.

Key unstated prerequisites needed before this node is ready for formalization:

- Spectral structure of the second-moment matrix of spherical Gaussian mixtures.
- Matrix perturbation (Davis–Kahan type) bounds for empirical top-$k$ subspaces.
- Gaussian concentration of norms in low-dimensional projections with a union bound over samples.

## Depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Proof depends on

- [Hardness of density estimation for Gaussian mixtures](../../cryptographic-hardness-of-learning/hardness-of-density-estimation-for-gaussian-mixtures.md)

## Sources

- S. Vempala and G. Wang, "A spectral algorithm for learning mixture models", Journal of Computer and System Sciences 68(4) (2004), 841–860, [doi:10.1016/j.jcss.2003.11.008](https://doi.org/10.1016/j.jcss.2003.11.008) (main theorem for spherical Gaussian mixtures).

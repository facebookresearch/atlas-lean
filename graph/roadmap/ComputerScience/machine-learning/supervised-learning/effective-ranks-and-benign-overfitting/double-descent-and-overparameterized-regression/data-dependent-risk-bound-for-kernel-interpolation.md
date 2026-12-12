# Data-dependent risk bound for minimum-norm kernel interpolation

In high dimension $d \asymp n$, minimum-RKHS-norm interpolation with a smooth inner-product kernel admits a data-dependent upper bound on its expected squared prediction error, with an implicit ridge $\gamma / \beta$ coming from the curvature of the kernel.

Assume (A.1)–(A.4) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md), with curvature constants $\alpha, \beta, \gamma$, and let $\hat{f}$ be the [minimum-RKHS-norm interpolator](minimum-norm-kernel-interpolator.md) of the data. Let $\lambda_j(A)$ denote the eigenvalues of a symmetric matrix $A$, in decreasing order. Define

$$
\phi_{n,d}(X, f_*) := \frac{8 \sigma^2 \|\Sigma_d\|_{\mathrm{op}}}{d} \sum_{j=1}^{n} \frac{\lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^\top\bigr)}{\Bigl[\frac{\gamma}{\beta} + \lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^\top\bigr)\Bigr]^2} + \|f_*\|_{\mathcal{H}}^2 \inf_{0 \le k \le n} \left\{ \frac{1}{n} \sum_{j > k} \lambda_j\bigl(K(X, X)\bigr) + 2M \sqrt{\frac{k}{n}} \right\}.
$$

The source writes $\lambda_j(K_X K_X^*)$ in the second term; its nonzero eigenvalues are those of $K(X, X)$. Let $\delta \in (0, 1)$. Then for $d$ large enough, with probability at least $1 - 2\delta - d^{-2}$ with respect to the draw of $X$,

$$
\mathbb{E}_{Y \mid X} \|\hat{f} - f_*\|_{L^2_\mu}^2 \le \phi_{n,d}(X, f_*) + \epsilon(n, d), \qquad \epsilon(n, d) = O\bigl(d^{-\frac{m}{8+m}} \log^{4.1} d\bigr) + O\bigl(n^{-1/2} \log^{0.5}(n / \delta)\bigr).
$$

The first term of $\phi_{n,d}$ bounds the variance and the second the bias. Here $\alpha$ carries the factor $\tfrac12$ of El Karoui's rank-one coefficient; Liang and Rakhlin's Eq. (3.3) prints $\alpha$ without it.

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)
- [Minimum-RKHS-norm kernel interpolator](minimum-norm-kernel-interpolator.md)

## Proof depends on

- [Bias–variance decomposition of kernel interpolation](bias-variance-decomposition-of-kernel-interpolation.md)
- [Variance bound for minimum-norm kernel interpolation](variance-bound-for-minimum-norm-kernel-interpolation.md)
- [Bias bound for minimum-norm kernel interpolation](bias-bound-for-minimum-norm-kernel-interpolation.md)

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 3, Theorem 1, Eqs. (3.4)–(3.5), and its proof in Section 5.

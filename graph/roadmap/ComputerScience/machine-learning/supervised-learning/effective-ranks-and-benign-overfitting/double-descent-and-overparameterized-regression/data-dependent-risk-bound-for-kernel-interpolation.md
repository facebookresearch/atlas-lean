# Data-dependent risk bound for minimum-norm kernel interpolation

In high dimension $d \asymp n$, minimum-RKHS-norm interpolation with a smooth inner-product kernel $h$ with $h(0) = h''(0) = 0$ admits a data-dependent upper bound on its expected squared prediction error, with an implicit ridge $\gamma / \beta$ coming from the curvature of the kernel.

Assume (A.1)–(A.4) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md), with curvature constants $\beta$ and $\gamma$, and assume $\beta > 0$, $\gamma \ge \gamma_0$ for some $\gamma_0 > 0$ independent of $d$ and $\|f_*\|_{\mathcal{H}} \le 1$. Assume in addition that $h(0) = 0$ and $h''(0) = 0$, so that the curvature constant $\alpha$ vanishes. On the event that $K(X, X)$ is invertible, let $\hat{f}$ be the [minimum-RKHS-norm interpolator](minimum-norm-kernel-interpolator.md) of the data. Let $\lambda_j(A)$ denote the eigenvalues of a symmetric matrix $A$, in decreasing order. Define

$$
\phi_{n,d}(X, f_*) := \frac{8 \sigma^2 \|\Sigma_d\|_{\mathrm{op}}}{d} \sum_{j=1}^{n} \frac{\lambda_j\bigl(\frac{X X^\top}{d}\bigr)}{\Bigl[\frac{\gamma}{\beta} + \lambda_j\bigl(\frac{X X^\top}{d}\bigr)\Bigr]^2} + \|f_*\|_{\mathcal{H}}^2 \inf_{0 \le k \le n} \left\{ \frac{1}{n} \sum_{j > k} \lambda_j\bigl(K(X, X)\bigr) + 2M \sqrt{\frac{k}{n}} \right\}
$$

and, for $\delta \in (0, 1)$,

$$
\epsilon(n, d) := \frac{8 \sigma^2}{\gamma^2} d^{-\frac{m}{8+m}} \log^{4.1} d + 3M \sqrt{\frac{\log(2(n+1)/\delta)}{2n}}.
$$

Then for $d$ large enough, with probability at least $1 - 2\delta - d^{-2}$ with respect to the draw of $X$, the matrix $K(X, X)$ is invertible and

$$
\mathbb{E}_{Y \mid X} \|\hat{f} - f_*\|_{L^2_\mu}^2 \le \phi_{n,d}(X, f_*) + \epsilon(n, d).
$$

The two terms of $\phi_{n,d}$, with the matching terms of $\epsilon(n, d)$, bound the variance $\mathbf{V}$ and the bias $\mathbf{B}$ of the [bias–variance decomposition](bias-variance-decomposition-of-kernel-interpolation.md), respectively.

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)
- [Minimum-RKHS-norm kernel interpolator](minimum-norm-kernel-interpolator.md)
- [Bias–variance decomposition of kernel interpolation](bias-variance-decomposition-of-kernel-interpolation.md)

## Proof depends on

- [Bias–variance decomposition of kernel interpolation](bias-variance-decomposition-of-kernel-interpolation.md)
- [Variance bound for minimum-norm kernel interpolation](variance-bound-for-minimum-norm-kernel-interpolation.md)
- [Bias bound for minimum-norm kernel interpolation](bias-bound-for-minimum-norm-kernel-interpolation.md)

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 3, Theorem 1, Eqs. (3.4)–(3.5), p. 1333, and the remark after it on its two terms; Section 5, p. 1337 (the proof through Lemma 5.1 and Sections 5.2 and 5.3); read in the authors' copy of the published article, <http://tyliang.github.io/papers/2020-liang-rakhlin-aos/LR-2020-AOS.pdf>.

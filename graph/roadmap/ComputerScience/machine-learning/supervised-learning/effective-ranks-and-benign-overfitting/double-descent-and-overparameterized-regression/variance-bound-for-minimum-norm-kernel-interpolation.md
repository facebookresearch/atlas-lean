# Variance bound for minimum-norm kernel interpolation

Assume (A.1)–(A.4) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md), with curvature constants $\alpha, \beta, \gamma$ and linearized kernel $K^{\mathrm{lin}}(X, X) = \gamma I_n + \alpha \mathbf{1}\mathbf{1}^\top + \beta X X^*/d$, and assume $\beta > 0$, $\gamma > 0$ and $\alpha \ge 0$. Let $\mathbf{V}$ be the variance of the minimum-RKHS-norm interpolator in the [bias–variance decomposition](bias-variance-decomposition-of-kernel-interpolation.md). Let $\delta \in (0, 1)$ and $\theta = \tfrac12 - \tfrac{2}{8+m}$, and let $\lambda_j(A)$ denote the eigenvalues of a symmetric matrix $A$. Then for $d$ large enough, with probability at least $1 - \delta - d^{-2}$ with respect to the draw of $X$,

$$
\mathbf{V} \le \frac{8 \sigma^2 \|\Sigma_d\|_{\mathrm{op}}}{d} \sum_{j=1}^{n} \frac{\lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^\top\bigr)}{\Bigl[\frac{\gamma}{\beta} + \lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^\top\bigr)\Bigr]^2} + 8 \sigma^2 h(0)^2 \bigl\| K^{\mathrm{lin}}(X, X)^{-1} \mathbf{1} \bigr\|^2 + \frac{8 \sigma^2}{\gamma^2} d^{-(4\theta - 1)} \log^{4.1} d,
$$

where $\mathbf{1} \in \mathbb{R}^n$ is the all-ones vector and $\|\cdot\|$ the Euclidean norm.

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)
- [Bias–variance decomposition of kernel interpolation](bias-variance-decomposition-of-kernel-interpolation.md)

## Proof depends on

- [Operator-norm linearization of inner-product kernel matrices](operator-norm-linearization-of-kernel-matrices.md)
- [Linearization of the kernel at a test point](kernel-linearization-at-a-test-point.md)

## Expansion

- A settled source for this bound with the term $8 \sigma^2 h(0)^2 \| K^{\mathrm{lin}}(X, X)^{-1} \mathbf{1} \|^2$ and El Karoui's coefficient $\alpha$; Liang and Rakhlin's Theorem 2 omits both. Its proof needs the [linearization of the kernel at a test point](kernel-linearization-at-a-test-point.md) without the hypothesis $h(0)=0$, and the [operator-norm linearization](operator-norm-linearization-of-kernel-matrices.md) with this $\alpha$.

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 5.2, Theorem 2, Eq. (5.4), and its proof, Eqs. (5.5)–(5.11).

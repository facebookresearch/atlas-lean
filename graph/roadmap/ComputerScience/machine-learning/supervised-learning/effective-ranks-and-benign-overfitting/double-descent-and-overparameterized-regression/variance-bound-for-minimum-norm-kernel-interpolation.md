# Variance bound for minimum-norm kernel interpolation

Assume (A.1)–(A.4) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md), with curvature constants $\alpha, \beta, \gamma$ and linearized kernel $K^{\mathrm{lin}}(X, X) = \gamma I_n + \alpha \mathbf{1}\mathbf{1}^\top + \beta X X^*/d$, and assume $\beta > 0$, $\gamma > 0$ and $\alpha \ge 0$. The source does not state these three conditions, but its bound divides by $\beta$ and $\gamma$ and its proof uses $\lambda_{\min}(K^{\mathrm{lin}}(X, X)) \ge \gamma$ and $\alpha \beta \ge 0$; assuming them only narrows the statement. Let $\mathbf{V}$ be the variance of the minimum-RKHS-norm interpolator in the [bias–variance decomposition](bias-variance-decomposition-of-kernel-interpolation.md). Let $\delta \in (0, 1)$ and $\theta = \tfrac12 - \tfrac{2}{8+m}$, and let $\lambda_j(A)$ denote the eigenvalues of a symmetric matrix $A$. Then for $d$ large enough, with probability at least $1 - \delta - d^{-2}$ with respect to the draw of $X$,

$$
\mathbf{V} \le \frac{8 \sigma^2 \|\Sigma_d\|_{\mathrm{op}}}{d} \sum_{j=1}^{n} \frac{\lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^\top\bigr)}{\Bigl[\frac{\gamma}{\beta} + \lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^\top\bigr)\Bigr]^2} + 8 \sigma^2 h(0)^2 \bigl\| K^{\mathrm{lin}}(X, X)^{-1} \mathbf{1} \bigr\|^2 + \frac{8 \sigma^2}{\gamma^2} d^{-(4\theta - 1)} \log^{4.1} d,
$$

where $\mathbf{1} \in \mathbb{R}^n$ is the all-ones vector and $\|\cdot\|$ the Euclidean norm.

Two corrections to the published Theorem 2 are documented here. First, $\alpha$ carries the factor $\tfrac12$ of El Karoui's rank-one coefficient; Liang and Rakhlin's Eq. (3.3) prints $\alpha$ without it. Second, the published bound has no term $8 \sigma^2 h(0)^2 \| K^{\mathrm{lin}}(X, X)^{-1} \mathbf{1} \|^2$. Its proof linearizes the kernel at the test point without the constant $h(0)$ (see [Linearization of the kernel at a test point](kernel-linearization-at-a-test-point.md)), and carrying $h(0)$ through the same steps gives this term; the cross term vanishes because $\mathbb{E}_\mu \mathbf{x} = 0$ under (A.2).

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)
- [Bias–variance decomposition of kernel interpolation](bias-variance-decomposition-of-kernel-interpolation.md)

## Proof depends on

- [Operator-norm linearization of inner-product kernel matrices](operator-norm-linearization-of-kernel-matrices.md)
- [Linearization of the kernel at a test point](kernel-linearization-at-a-test-point.md)

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 5.2, Theorem 2, Eq. (5.4), and its proof, Eqs. (5.5)–(5.11).

# Data-dependent risk bound for minimum-norm kernel interpolation

In high dimension $d \asymp n$, minimum-RKHS-norm interpolation with a smooth inner-product kernel admits a data-dependent upper bound on its expected squared prediction error, with an implicit ridge $\gamma / \beta$ coming from the curvature of the kernel.

Assume (A.1)–(A.4) of the [high-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md), with curvature constants $\alpha, \beta, \gamma$ and linearized kernel $K^{\mathrm{lin}}(X, X) = \gamma I_n + \alpha \mathbf{1}\mathbf{1}^\top + \beta X X^*/d$, and assume $\beta > 0$, $\gamma > 0$ and $\alpha \ge 0$. Let $\hat{f}$ be the [minimum-RKHS-norm interpolator](minimum-norm-kernel-interpolator.md) of the data. Let $\lambda_j(A)$ denote the eigenvalues of a symmetric matrix $A$, in decreasing order. Define

$$
\phi_{n,d}(X, f_*) := \frac{8 \sigma^2 \|\Sigma_d\|_{\mathrm{op}}}{d} \sum_{j=1}^{n} \frac{\lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^\top\bigr)}{\Bigl[\frac{\gamma}{\beta} + \lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^\top\bigr)\Bigr]^2} + 8 \sigma^2 h(0)^2 \bigl\| K^{\mathrm{lin}}(X, X)^{-1} \mathbf{1} \bigr\|^2 + \|f_*\|_{\mathcal{H}}^2 \inf_{0 \le k \le n} \left\{ \frac{1}{n} \sum_{j > k} \lambda_j\bigl(K(X, X)\bigr) + 2M \sqrt{\frac{k}{n}} \right\}.
$$

Let $\delta \in (0, 1)$. Then for $d$ large enough, with probability at least $1 - 2\delta - d^{-2}$ with respect to the draw of $X$,

$$
\mathbb{E}_{Y \mid X} \|\hat{f} - f_*\|_{L^2_\mu}^2 \le \phi_{n,d}(X, f_*) + \epsilon(n, d), \qquad \epsilon(n, d) = O\bigl(d^{-\frac{m}{8+m}} \log^{4.1} d\bigr) + O\bigl(n^{-1/2} \log^{0.5}(n / \delta)\bigr).
$$

Here $\mathbf{1} \in \mathbb{R}^n$ is the all-ones vector and $\|\cdot\|$ the Euclidean norm. The first two terms of $\phi_{n,d}$ bound the variance and the last the bias.

## Remarks

The source's claims beyond the statement above. "Without loss of generality, we take as an illustration the nonlinearity $h(t) = \exp(2t)$ and $K(x, x') = \exp(2\langle x, x'\rangle/d)$, with the implicit regularization $\mathbf{r} := \gamma/\beta \asymp (\operatorname{Tr}(\Sigma_d)/d)^2$. In our discussion, we take both $n$ and $d$ large enough so that the residuals in Theorem 1 are negligible." (Section 4, p. 1334.) "For simplicity, we consider Gaussian $\mathbf{x}$. Corollary 4.1 (General spectral decay: $n > d$). Consider general eigenvalue decay with $\|\Sigma_d\|_{\mathrm{op}} \le 1$. Then with high probability, $\mathbf{V} \precsim \frac{\operatorname{Tr}(\Sigma_d^{-1})}{n}$, $\mathbf{B} \precsim \mathbf{r} + \frac{\operatorname{Tr}(\Sigma_d)}{d}$." (Section 4, p. 1335.) "Again consider $\mathbf{x}$ being Gaussian for simplicity." (Section 4, p. 1336.) "Corollary 4.2 (General spectral decay: $d > n$). With high probability, it holds that $\mathbf{V} \precsim \frac{n}{d} \frac{1}{4\mathbf{r}}$, $\mathbf{B} \precsim \mathbf{r} + \frac{\operatorname{Tr}(\Sigma_d)}{d}$." (Section 4, p. 1337.)

## Depends on

- [High-dimensional inner-product kernel model](high-dimensional-inner-product-kernel-model.md)
- [Minimum-RKHS-norm kernel interpolator](minimum-norm-kernel-interpolator.md)

## Proof depends on

- [Bias–variance decomposition of kernel interpolation](bias-variance-decomposition-of-kernel-interpolation.md)
- [Variance bound for minimum-norm kernel interpolation](variance-bound-for-minimum-norm-kernel-interpolation.md)
- [Bias bound for minimum-norm kernel interpolation](bias-bound-for-minimum-norm-kernel-interpolation.md)

## Expansion

- A settled source for this bound with the term $8 \sigma^2 h(0)^2 \| K^{\mathrm{lin}}(X, X)^{-1} \mathbf{1} \|^2$ in $\phi_{n,d}$ and El Karoui's coefficient $\alpha$. Its variance part is the [variance bound](variance-bound-for-minimum-norm-kernel-interpolation.md), a node for the same reason.

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 3, Theorem 1, Eqs. (3.4)–(3.5), and its proof in Section 5; Section 4, pp. 1334–1337, and Corollaries 4.1 and 4.2, quoted under Remarks; read in the authors' copy of the published article, <http://tyliang.github.io/papers/2020-liang-rakhlin-aos/LR-2020-AOS.pdf>.

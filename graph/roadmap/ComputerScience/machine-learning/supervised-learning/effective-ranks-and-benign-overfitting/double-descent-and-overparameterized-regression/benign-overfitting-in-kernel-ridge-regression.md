# High-dimensional generalization of minimum-norm kernel interpolation

In high dimension $d \asymp n$, minimum-RKHS-norm interpolation with a smooth inner-product kernel admits a data-dependent upper bound on its expected squared prediction error, with an implicit ridge constant $h(\tau) - h(0) - h'(0)\tau$ where $\tau = \operatorname{tr}(\Sigma)/d$.

Let $x_1, \dots, x_n \in \mathbb{R}^d$ be i.i.d. covariates with covariance $\Sigma_d$, and let $K(x, x') = h(\langle x, x' \rangle / d)$ be an inner-product kernel. Assume Liang and Rakhlin's (A.1)–(A.4):

- (A.1) $c \le d / n \le C$ for universal constants $c, C \in (0, \infty)$, and $\|\Sigma_d\|_{\mathrm{op}} \le 1$;
- (A.2) the standardized vectors $z_i = \Sigma_d^{-1/2} x_i$ are i.i.d., with coordinates $z_i(k)$, $1 \le k \le d$, i.i.d. of mean $0$ and variance $1$ and $|z_i(k)| \le C d^{2/(8 + m)}$ for some $m > 0$;
- (A.3) $\mathbb{E}[(f^*(x) - y)^2 \mid x] \le \sigma^2$ for all $x$;
- (A.4) $K(x, x) \le M$, and $h$ is a nonlinear function, smooth in a neighbourhood of $0$.

Let $\alpha = h(0) + h''(0) \operatorname{tr}(\Sigma_d^2) / d^2$, $\beta = h'(0)$ and $\gamma = h(\operatorname{tr}(\Sigma_d)/d) - h(0) - h'(0) \operatorname{tr}(\Sigma_d)/d$, and let $\hat{f}$ be the minimum-RKHS-norm interpolator of $y_i = f^*(x_i) + \varepsilon_i$. Define

$$
\phi_{n,d}(X, f^*) = \frac{8 \sigma^2 \|\Sigma_d\|_{\mathrm{op}}}{d} \sum_j \frac{\lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^*\bigr)}{\Bigl(\frac{\gamma}{\beta} + \lambda_j\bigl(\frac{X X^*}{d} + \frac{\alpha}{\beta} \mathbf{1}\mathbf{1}^*\bigr)\Bigr)^2} + \|f^*\|_{\mathcal{H}}^2 \inf_{0 \le k \le n} \Bigl\{ \frac{1}{n} \sum_{j > k} \lambda_j(K_X K_X^*) + 2M \sqrt{\frac{k}{n}} \Bigr\},
$$

with $K_X$ the kernel matrix as normalized in the source. Then (Theorem 1, Eqs. (3.4)–(3.5)), for $d$ large enough, with probability at least $1 - 2\delta - d^{-2}$ over the design,

$$
\mathbb{E}_{Y \mid X} \|\hat{f} - f^*\|_{L^2_\mu}^2 \le \phi_{n,d}(X, f^*) + \epsilon(n, d), \qquad \epsilon(n, d) = O\bigl(d^{-\frac{m}{8 + m}} \log^{4.1} d\bigr) + O\bigl(n^{-1/2} \log^{0.5}(n / \delta)\bigr).
$$

The first term of $\phi_{n,d}$ bounds the variance and the second the bias.

## Depends on

- [Kernel ridge regression fit](../../../../../Analysis/hilbert-spaces/kernels-and-reproducing-kernel-hilbert-spaces/representer-theorem/kernel-ridge-fit.md)
- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Proof depends on

- [Kernel ridge regression fit](../../../../../Analysis/hilbert-spaces/kernels-and-reproducing-kernel-hilbert-spaces/representer-theorem/kernel-ridge-fit.md)
- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Expansion

A complete expansion formalizes the kernel linearization of Liang and Rakhlin (2020):

1. **El Karoui-type entrywise Taylor expansion of $K(X, X)$ (Proposition 1).** Show under Assumptions (A.1)–(A.4) that $K(X, X)$ concentrates in operator norm around $K^{\mathrm{lin}}$ (equal to $\alpha \mathbf{1}\mathbf{1}^\top + \beta X X^\top / d + \gamma_0 I_n$, $\gamma_0 = \gamma$) with $\alpha = h(0) + h''(0) \operatorname{tr}(\Sigma^2)/d^2$.
2. **Data-dependent bias and variance bounds (Theorem 1).** Bound the variance via the resolvent comparison (5.5) and Proposition A.2 of the published proof, giving the first term of $\phi_{n,d}$, and the bias via the empirical kernel eigenvalue tail, giving the second.
3. **Spectral-decay corollaries.** Deduce explicit vanishing-risk rates when the eigenvalues of $\Sigma$ decay polynomially.

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: kernel "ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, assumptions (A.1)–(A.4), Theorem 1 (Eqs. (3.3)–(3.5)) and Proposition 1. <https://doi.org/10.1214/19-AOS1849>

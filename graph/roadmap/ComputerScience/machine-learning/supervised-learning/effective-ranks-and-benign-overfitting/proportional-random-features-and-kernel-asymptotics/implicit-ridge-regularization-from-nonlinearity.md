# Implicit ridge regularization of finite-width random feature models

For finite-width random feature ridge regression with $P$ features and $N$ training points ($\gamma = P/N$), the expected predictor over the random weights approximates exact kernel ridge regression with a strictly larger effective ridge penalty $\tilde{\lambda} > \lambda$ solving a self-consistent spectral equation.

Let $N, P > 0$, set $\gamma = P / N$, let $K$ be the limiting positive-definite kernel with $N \times N$ empirical Gram matrix having eigenvalues $d_1, \dots, d_N \ge 0$, and let $\lambda > 0$ be the explicit ridge penalty. Let $\hat{f}_{\lambda, \gamma}^{(\mathrm{RF})}$ be the random-features ridge predictor with $P$ random features and let $\hat{f}_{\tilde{\lambda}}^{(K)}$ be the kernel ridge regression predictor with effective ridge $\tilde{\lambda} > \lambda$ defined as the unique positive root of the self-consistent equation

$$
\tilde{\lambda} = \lambda + \frac{\tilde{\lambda}}{\gamma} \cdot \frac{1}{N} \sum_{i=1}^N \frac{d_i}{\tilde{\lambda} + d_i}.
$$

Then (Jacot, Simsek, Spadaro, Hongler, and Gabriel, Theorem 4.1, Equation (8)) under their Gaussian random-feature assumptions, there exists a constant $c > 0$ depending on $\lambda$, $\gamma$, and $\operatorname{Tr}(K)/N$ such that for every test point $x$,

$$
\left|\mathbb{E}\bigl[\hat{f}_{\lambda, \gamma}^{(\mathrm{RF})}(x)\bigr] - \hat{f}_{\tilde{\lambda}}^{(K)}(x)\right| \le \frac{c \sqrt{K(x, x)} \, \|y\|_{K^{-1}}}{P}.
$$

Because $\tilde{\lambda} > \lambda$ strictly, sampling finitely many random features acts as an implicit additive ridge regularizer on the expected predictor.

## Depends on

- [Random-features ridge regression model in the proportional regime](random-features-ridge-model.md)
- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Stieltjes transform of a probability measure](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Sources

- A. Jacot, B. Simsek, F. Spadaro, C. Hongler, and F. Gabriel, *Implicit regularization of random feature models*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119, 4631–4640, Theorem 4.1, Equation (8). <https://proceedings.mlr.press/v119/jacot20a.html>

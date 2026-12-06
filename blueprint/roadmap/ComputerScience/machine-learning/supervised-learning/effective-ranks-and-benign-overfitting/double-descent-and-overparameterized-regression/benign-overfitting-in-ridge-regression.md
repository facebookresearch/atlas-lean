# Non-asymptotic benign overfitting bounds for ridge regression

For overparameterized ridge regression $\hat{\theta}_\lambda = X^\top(X X^\top + \lambda I_n)^{-1} y$ with positive, zero, or mildly negative $\lambda$, non-asymptotic bias and variance bounds are governed by the tail-shifted penalty $\lambda + \sum_{i > k} \lambda_i$.

In the separable Hilbert-space linear regression model with covariance $\Sigma = \operatorname{diag}(\lambda_1, \lambda_2, \dots)$ ($\lambda_1 \ge \lambda_2 \ge \dots \ge 0$, $\operatorname{tr}(\Sigma) < \infty$) and independent sub-Gaussian standardized coordinates (with $\sigma_x$-sub-Gaussian norm), consider the dual ridge estimator

$$
\hat{\theta}_\lambda = X^\top \bigl(X X^\top + \lambda I_n\bigr)^{-1} y,
$$

which is well-defined for every $\lambda \in \mathbb{R}$ such that the regularized Gram matrix $X X^\top + \lambda I_n$ is strictly positive definite (including $\lambda = 0$ when $X$ has full row rank, and mildly negative $\lambda$).

Fix an index $k < n$ and let $A_k = \lambda I_n + \sum_{i > k} \lambda_i z_i z_i^\top$ be the regularized tail Gram matrix, with tail effective-rank ratio $\rho_k = (\lambda + \sum_{i > k} \lambda_i) / (n \lambda_{k+1})$.

1. **Nonnegative ridge ($\lambda \ge 0$; Tsigler and Bartlett, Theorem 1).** Suppose $\delta < 1 - 4 e^{-n / c_x^2}$ and that with probability at least $1 - \delta$, $A_k$ is positive definite with condition number $\kappa(A_k) = \lambda_{\max}(A_k) / \lambda_{\min}(A_k) \le L$ ($L \ge 1$). Then for any $t > 0$ (and a constant $c_x$ depending only on $\sigma_x$), $\rho_k \ge 1 / (c_x L)$ and with probability at least $1 - \delta - 20 e^{-t / c_x}$ the conditional bias and variance satisfy

    $$
    \frac{V_X(\hat{\theta}_\lambda)}{\sigma^2 t L^2} \le c_x \left( \frac{k}{n} + n \, \frac{\sum_{i > k} \lambda_i^2}{\bigl(\lambda + \sum_{i > k} \lambda_i\bigr)^2} \right),
    $$

    $$
    \frac{B_X(\hat{\theta}_\lambda; \theta^*)}{L^4} \le c_x \left[ \left(\frac{\lambda + \sum_{i > k} \lambda_i}{n}\right)^2 \|\Sigma_{0:k}^{-1/2} \theta^*_{0:k}\|_2^2 + \|\Sigma_{k:\infty}^{1/2} \theta^*_{k:\infty}\|_2^2 \right].
    $$

2. **Negative ridge and matching lower bounds (Theorems 1, 5, and 7, Corollary 8).** For general $\lambda \in \mathbb{R}$ (including mildly negative $\lambda$ with $A_k \succ 0$), the general part of Theorem 1 gives upper bounds in terms of the extreme eigenvalues $\mu_1(A_k^{-1})$ and $\mu_n(A_k^{-1})$, while Theorem 5 provides matching lower bounds and Theorem 7 / Corollary 8 characterize regimes where negative $\lambda$ improves upon $\lambda = 0$.

## Depends on

- [Effective rank $r_k$](../eff-rank.md)
- [Effective rank $R_k$](../eff-rank-large.md)
- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Benign overfitting of minimum-norm interpolation in linear regression](../benign-overfitting-of-minimum-norm-interpolation-in-linear-r.md)

## Proof depends on

- [Effective rank $r_k$](../eff-rank.md)
- [Effective rank $R_k$](../eff-rank-large.md)
- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Benign overfitting of minimum-norm interpolation in linear regression](../benign-overfitting-of-minimum-norm-interpolation-in-linear-r.md)

## Expansion

A complete expansion formalizes the Tsigler–Bartlett (2023) condition-number framework:

1. **Deterministic matrix-algebra bounds under $\kappa(A_k) \le L$ (Lemma 6 / Theorem 1).** Separate the deterministic Woodbury head–tail decomposition for $\hat{\theta}_\lambda = X^\top (X X^\top + \lambda I_n)^{-1} y$ from the probabilistic concentration of $A_k$.
2. **High-probability verification of $\kappa(A_k) \le L$.** Apply sub-exponential matrix concentration to the tail Gram matrix $A_k$ under the effective-rank hypothesis.
3. **Matching lower bounds and negative-ridge corollary (Theorem 5).** Formalize the lower-bound hypotheses and deduce when optimal $\lambda$ can be strictly negative.

## Sources

- A. Tsigler and P. L. Bartlett, *Benign overfitting in ridge regression*, Journal of Machine Learning Research 24(123) (2023), 1–76, Theorems 1, 5, and 7 and Corollary 8. <https://jmlr.org/papers/v24/22-1398.html>

# Non-asymptotic benign overfitting bounds for ridge regression

For overparameterized ridge regression $\hat{\theta}_\lambda = X^\top(X X^\top + \lambda I_n)^{-1} y$ with positive, zero, or mildly negative $\lambda$, non-asymptotic bias and variance bounds are governed by the tail-shifted penalty $\lambda + \sum_{i > k} \lambda_i$.

In the separable Hilbert-space linear regression model with covariance $\Sigma = \operatorname{diag}(\lambda_1, \lambda_2, \dots)$ ($\lambda_1 \ge \lambda_2 \ge \dots \ge 0$, $\operatorname{tr}(\Sigma) < \infty$) and independent sub-Gaussian standardized coordinates (with $\sigma_x$-sub-Gaussian norm), consider the dual ridge estimator

$$
\hat{\theta}_\lambda = X^\top \bigl(X X^\top + \lambda I_n\bigr)^{-1} y,
$$

which is well-defined for every $\lambda \in \mathbb{R}$ such that the regularized Gram matrix $X X^\top + \lambda I_n$ is strictly positive definite (including $\lambda = 0$ when $X$ has full row rank, and mildly negative $\lambda$).

For an index $k$ let $A_k = \lambda I_n + \sum_{i > k} \lambda_i z_i z_i^\top$ be the regularized tail Gram matrix, with tail effective-rank ratio $\rho_k = (\lambda + \sum_{i > k} \lambda_i) / (n \lambda_{k+1})$. Write $B$ for the bias $\|\hat{\theta}(X\theta^*) - \theta^*\|_\Sigma^2$ and $V = \mathbb{E}_\varepsilon \|\hat{\theta}(\varepsilon)\|_\Sigma^2 / v_\varepsilon^2$ for the variance normalized by the noise level $v_\varepsilon^2$. The two assumptions are *NoncritReg*$(k, \gamma)$: $\lambda > -\gamma \sum_{i > k} \lambda_i$; and *CondNum*$(k, \delta, L)$: with probability at least $1 - \delta$, $A_k$ is positive definite with condition number at most $L$.

1. **Main bound (Tsigler and Bartlett, Theorem 1).** Fix constants $b > 0$, $\gamma \in [0, 1)$ and $L > 0$, and let $k^* = \min\{\kappa : \rho_\kappa > b\}$. There is a constant $c$ depending only on $\sigma_x, b, \gamma, L$ such that: if NoncritReg$(\bar{k}, \gamma)$ and CondNum$(\bar{k}, \delta, L)$ hold for some $\bar{k} < n / c$ and $\delta < 1 - c e^{-n/c}$, then with $k = \min(\bar{k}, k^*)$, with probability at least $1 - c e^{-n/c} - \delta$,

    $$
    \frac{B}{c} \le \|\theta^*_{k:\infty}\|_{\Sigma_{k:\infty}}^2 + \|\theta^*_{0:k}\|_{\Sigma_{0:k}^{-1}}^2 \left(\frac{\lambda + \sum_{i > k} \lambda_i}{n}\right)^2, \qquad \frac{V}{c} \le \frac{k}{n} + \frac{n \sum_{i > k} \lambda_i^2}{\bigl(\lambda + \sum_{i > k} \lambda_i\bigr)^2}.
    $$

    Moreover $\rho_k \ge c^{-1}$.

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
3. **General upper bound (Theorem 5).** For any $k < n / c$ with $A_k$ positive definite (any sign of $\lambda$), bound $B$ and $V$ above, with probability at least $1 - c e^{-n/c}$ ($c$ depending only on $\sigma_x$), in terms of the extreme eigenvalues of $A_k^{-1}$.
4. **Lower bounds and negative ridge.** Formalize the variance and bias lower bounds of Lemmas 7 and 8 under their additional assumptions (in particular a random-sign prior on $\theta^*$ and bias averaged over it), and Theorem 10, which shows that the lower bound matches the upper bound; the negative-$\lambda$ results are in Section 8.

## Sources

- A. Tsigler and P. L. Bartlett, *Benign overfitting in ridge regression*, Journal of Machine Learning Research 24(123) (2023), 1–76, Theorem 1, Theorem 5, Lemmas 7 and 8, and Theorem 10. <https://jmlr.org/papers/v24/22-1398.html>

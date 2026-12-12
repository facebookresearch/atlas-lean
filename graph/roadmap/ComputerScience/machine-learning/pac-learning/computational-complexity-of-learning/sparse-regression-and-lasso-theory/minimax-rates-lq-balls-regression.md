# Minimax rates of estimation for high-dimensional linear regression over lq balls

For high-dimensional linear regression with coefficients in an $\ell_q$ ball of radius $R_q$, $0 < q \le 1$, the minimax squared $\ell_2$ estimation rate is $R_q(\log d/n)^{1 - q/2}$ in the high-dimensional regime, attained by constrained least squares.

Let $y = X\beta^\star + w$ with $X \in \mathbb{R}^{n \times d}$ fixed, $w \sim N(0, \sigma^2I_n)$, $q \in (0,1]$ and $\mathbb{B}_q(R_q) = \{\beta : \sum_j|\beta_j|^q \le R_q\}$. Column normalization: $\frac{1}{\sqrt n}\max_j\|X_j\|_2 \le \kappa_c$. Restricted curvature: $\frac{1}{\sqrt n}\|X\theta\|_2 \ge \kappa_\ell\|\theta\|_2 - f_\ell(R_q, n, d)$ for all $\theta \in \mathbb{B}_q(2R_q)$, with $\kappa_\ell > 0$.

Regime: $d/(R_qn^{q/2}) \ge c_\star d^{\kappa}$ for constants $c_\star, \kappa > 0$ (the source's condition (6)), and $R_q \ge \big(\sigma^2\log d/(\kappa_c^2n)\big)^{q/2}$, so that the rate below does not exceed the squared $\ell_2$-radius $R_q^{2/q}$ of the ball.

**Theorem (Raskutti-Wainwright-Yu).** (i) Under column normalization, in this regime, there is $c_q > 0$ (depending on $q$, $c_\star$ and $\kappa$) such that

$$
\inf_{\hat\beta}\sup_{\beta^\star \in \mathbb{B}_q(R_q)}\mathbb{E}\|\hat\beta - \beta^\star\|_2^2 \ge c_q\,R_q\Big(\frac{\sigma^2}{\kappa_c^2}\frac{\log d}{n}\Big)^{1 - q/2} .
$$

(ii) Under column normalization and restricted curvature with $f_\ell(R_q, n, d) = o\big(R_q^{1/2}(\log d/n)^{1/2 - q/4}\big)$, the constrained least-squares estimator over $\mathbb{B}_q(R_q)$ satisfies, for every $\beta^\star \in \mathbb{B}_q(R_q)$,

$$
\|\hat\beta - \beta^\star\|_2^2 \le C\,R_q\Big(\frac{\kappa_c^2}{\kappa_\ell^2}\,\frac{\sigma^2}{\kappa_\ell^2}\,\frac{\log d}{n}\Big)^{1 - q/2}
$$

with probability at least $1 - c_1\exp(-c_2\log d)$, for constants $C, c_1, c_2$, under the source's size and remainder assumptions stated above. Prediction-error analogues are separate results of the source and are not stated here.

## Expansion

The lower bound uses Fano's method with a packing of $\mathbb{B}_q(R_q)$ by sparse vectors of appropriate magnitude, whose metric entropy is of order $R_q^{2/(2-q)}(\log p)\,\varepsilon^{-2q/(2-q)}$, together with a Kullback-Leibler bound using the column normalization. The upper bound analyzes constrained least squares with a uniform bound on the Gaussian process $\sup_{\beta}\langle X^\top w, \beta\rangle$ over the $\ell_q$ ball and the restricted eigenvalue condition. A good expansion adds pages for the metric entropy of $\ell_q$ balls and the constrained least-squares analysis.

## Depends on

- [Lagrangian Lasso objective](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-objective.md)
- [Restricted eigenvalue condition](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/restricted-eigenvalue.md)

## Proof depends on

- [Fano minimax lower bound for estimation over a separated packing](../../../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)
- [$\ell_2$-error bound for the Lagrangian Lasso](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-l2-error-le.md)
- [Restricted eigenvalue condition](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/restricted-eigenvalue.md)

## Sources

- Garvesh Raskutti, Martin J. Wainwright, Bin Yu, *Minimax rates of estimation for high-dimensional linear regression over lq-balls*, IEEE Transactions on Information Theory 57(10) (2011), condition on the scaling of (n, d, R_q), Assumptions 1-2 and Theorems 1(a) and 2(a). <https://doi.org/10.1109/tit.2011.2165799>

# Principal components solve the factor least squares problem

Let $X$ be a real $T \times N$ matrix and $1 \le r \le T$. Let $\lambda_1 \ge \dots \ge \lambda_T \ge 0$ be the eigenvalues of the symmetric positive semidefinite matrix $S = XX'$, with an orthonormal basis of eigenvectors $v_1, \dots, v_T$, and put $\tilde F = \sqrt T\,(v_1, \dots, v_r)$.

**Theorem.**

1. For every $T \times r$ matrix $F$ with $F'F = T I_r$, the minimum of $\|X - FB\|^2$ over $r \times N$ matrices $B$ is attained uniquely at $B = F'X/T$ and equals $\operatorname{tr}(X'X) - T^{-1}\operatorname{tr}(F'XX'F)$.
2. Over $F$ with $F'F = T I_r$, $\operatorname{tr}(F'XX'F) \le T(\lambda_1 + \dots + \lambda_r)$, with equality at $F = \tilde F$.

Hence $(\tilde F, \tilde\Lambda)$ with $\tilde\Lambda' = \tilde F'X/T$ minimizes $\sum_{i,t}(X_{it} - \lambda_i'F_t)^2$ subject to $F'F/T = I_r$, and the minimum is $\operatorname{tr}(X'X) - (\lambda_1 + \dots + \lambda_r)$.

## Sources

- J. Bai, "Inferential theory for factor models of large dimensions", *Econometrica* 71(1):135–171, 2003, <https://doi.org/10.1111/1468-0262.00392>: Section 2, the paragraph defining the principal components estimator.

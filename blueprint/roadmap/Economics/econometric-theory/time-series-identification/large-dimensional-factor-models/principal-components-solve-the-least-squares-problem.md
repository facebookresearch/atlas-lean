# Principal components solve the factor least squares problem

Let $X$ be a real $T \times N$ matrix and $1 \le r \le T$. Let $\lambda_1 \ge \dots \ge \lambda_T \ge 0$ be the eigenvalues of the symmetric positive semidefinite matrix $S = XX'$, with an orthonormal basis of eigenvectors $v_1, \dots, v_T$, and put $\tilde F = \sqrt T\,(v_1, \dots, v_r)$.

**Theorem.**

1. For every $T \times r$ matrix $F$ with $F'F = T I_r$, the minimum of $\|X - FB\|^2$ over $r \times N$ matrices $B$ is attained uniquely at $B = F'X/T$ and equals $\operatorname{tr}(X'X) - T^{-1}\operatorname{tr}(F'XX'F)$.
2. Over $F$ with $F'F = T I_r$, $\operatorname{tr}(F'XX'F) \le T(\lambda_1 + \dots + \lambda_r)$, with equality at $F = \tilde F$.

Hence $(\tilde F, \tilde\Lambda)$ with $\tilde\Lambda' = \tilde F'X/T$ minimizes $\sum_{i,t}(X_{it} - \lambda_i'F_t)^2$ subject to $F'F/T = I_r$, and the minimum is $\operatorname{tr}(X'X) - (\lambda_1 + \dots + \lambda_r)$.

**Proof.** (1.) Put $\tilde B = F'X/T$. Then $F'(X - F\tilde B) = F'X - T\tilde B = 0$, so for every $B$ the columns of $X - F\tilde B$ are orthogonal to those of $F(\tilde B - B)$, and

$$
\|X - FB\|^2 = \|X - F\tilde B\|^2 + \|F(\tilde B - B)\|^2 = \|X - F\tilde B\|^2 + T\|\tilde B - B\|^2.
$$

This is minimized exactly at $B = \tilde B$. By the same orthogonality,

$$
\|X - F\tilde B\|^2 = \|X\|^2 - \|F\tilde B\|^2 = \operatorname{tr}(X'X) - T^{-1}\operatorname{tr}(X'FF'X),
$$

and $\operatorname{tr}(X'FF'X) = \operatorname{tr}(F'XX'F)$.

(2.) Write $F = \sqrt T\, U$ with $U'U = I_r$. By the eigenvector expansion $S = \sum_j \lambda_j v_j v_j'$,

$$
\operatorname{tr}(U'SU) = \sum_{j=1}^T \lambda_j w_j, \qquad w_j = \|U'v_j\|^2.
$$

The weights satisfy

$$
\sum_j w_j = \operatorname{tr}(U'(\sum_j v_jv_j')U) = \operatorname{tr}(U'U) = r.
$$

Also $0 \le w_j = v_j'UU'v_j \le \|v_j\|^2 = 1$, because $UU'$ is an orthogonal projection. Therefore

$$
\sum_j \lambda_j w_j - \sum_{j \le r}\lambda_j = \sum_{j \le r}\lambda_j(w_j - 1) + \sum_{j > r}\lambda_j w_j \le \lambda_r \sum_{j \le r}(w_j - 1) + \lambda_r \sum_{j > r} w_j = \lambda_r\Bigl(\sum_j w_j - r\Bigr) = 0,
$$

using $w_j - 1 \le 0$ with $\lambda_j \ge \lambda_r$ for $j \le r$, and $w_j \ge 0$ with $\lambda_j \le \lambda_r$ for $j > r$. For $U = (v_1, \dots, v_r)$, $w_j = 1$ for $j \le r$ and $0$ otherwise, so equality holds. Combining with part 1 gives the final claim.

The source states this reduction in Section 2 ("concentrating out $\Lambda$ … the problem is identical to maximizing $\operatorname{tr}(F'(XX')F)$") and the eigenvector solution without proof; the argument above, a case of Ky Fan's maximum principle, is written out here.

## Depends on

None.

## Proof depends on

- [Eigenvector basis equation with real eigenvalues](../../../../Analysis/inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/apply-eigenvector-basis-real.md): the orthonormal eigenvector basis of the symmetric matrix $XX'$, with real eigenvalues.

## Sources

- J. Bai, "Inferential theory for factor models of large dimensions", *Econometrica* 71(1):135–171, 2003, <https://doi.org/10.1111/1468-0262.00392>: Section 2, the paragraph defining the principal components estimator.

# Truncated-SVD regularized least squares

Let $T \ge n \ge 1$, let $X \in \mathbb{R}^{T\times n}$ with $X \ne 0$, and let $X = USV^\top$ be a thin singular value decomposition, given
as input (one exists: take the first $n$ columns of $U$ and the top $n \times n$ block of $\Sigma$ in the
[real singular value decomposition](../singular-value-decomposition/singular-value-decomposition-theorem/exists-orthogonal-group-rectangular-diag.md)): $U \in \mathbb{R}^{T\times n}$ with orthonormal columns ($U^\top U = I_n$), $V \in \mathbb{R}^{n\times n}$ orthogonal ($V^\top V = VV^\top = I_n$) and
$S = \operatorname{diag}(s_1, \dots, s_n)$ with $s_1 \ge \dots \ge s_n \ge 0$; since $X \ne 0$, $s_1 > 0$. Fix a tolerance $\kappa \in [1, \infty)$ and let

$$r = \#\{i : s_i > 0 \text{ and } s_1/s_i \le \kappa\}.$$

Because the $s_i$ are ordered, these indices are exactly $1, \dots, r$, and $r \ge 1$ because $s_1/s_1 = 1 \le \kappa$. Let $U_r$ and $V_r$ be the first
$r$ columns of $U$ and $V$, and $S_r = \operatorname{diag}(s_1, \dots, s_r)$, which is invertible. For $y \in \mathbb{R}^T$, the *regularized least-squares
estimator using truncated SVD* (RLS-TSVD) is

$$\hat b(r) = V_rS_r^{-1}U_r^\top y \in \mathbb{R}^n .$$

Two facts justify the name.

1. The principal components $Z_r = XV_r$ satisfy $Z_r = U_rS_r$ (take the first $r$ columns of $XV = US$), so $Z_r^\top Z_r = S_r^2$: the singular
   values of $Z_r$ are $s_1, \dots, s_r > 0$, $Z_r$ has full column rank, and its condition number is $s_1/s_r \le \kappa$.

2. If $r = n$, then $\hat b(n) = VS^{-1}U^\top y$ is the unique minimizer of $\lVert y - Xb\rVert_2^2$ over $b \in \mathbb{R}^n$ (ordinary least squares;
   $X$ then has independent columns, so a unique minimizer exists by [existence and uniqueness of the least-squares solution](exists-unique-rss-le.md)). Indeed,
   with $c = V^\top b$ and $UU^\top$ the orthogonal projection onto the column space of $U$,

    $$\lVert y - Xb\rVert_2^2 = \lVert(I - UU^\top)y\rVert_2^2 + \lVert U^\top y - Sc\rVert_2^2 ,$$

   which is minimized exactly when $Sc = U^\top y$, that is
   $c = S^{-1}U^\top y$, because all $s_i > 0$; and $b = Vc$.

In the source $X$ is the matrix of centred and scaled regressors; the definition does not need this.

## Depends on

- [Real singular value decomposition with nonincreasing singular values](../singular-value-decomposition/singular-value-decomposition-theorem/exists-orthogonal-group-rectangular-diag.md)
- [Existence and uniqueness of the least-squares solution](exists-unique-rss-le.md)

## Proof depends on

None.

## Sources

- K. L. Judd, L. Maliar and S. Maliar, "Numerically stable and accurate stochastic simulation approaches for solving dynamic economic models", *Quantitative Economics* 2(2):173–210, 2011, <https://doi.org/10.3982/QE14>, Section 4.4: equations (42)–(43).

# Davis–Kahan sin θ theorem with a population eigengap

Let $\Sigma$ and $\hat\Sigma$ be real symmetric $p \times p$ matrices with eigenvalues $\lambda_1 \ge \dots \ge \lambda_p$ and $\hat\lambda_1 \ge \dots \ge \hat\lambda_p$, listed with multiplicity. Fix $1 \le r \le s \le p$, put $d = s - r + 1$, and assume the eigengap

$$\delta = \min(\lambda_{r-1} - \lambda_r,\ \lambda_s - \lambda_{s+1}) > 0, \qquad \lambda_0 = +\infty,\ \lambda_{p+1} = -\infty .$$

Let $V = (v_r, \dots, v_s)$ and $\hat V = (\hat v_r, \dots, \hat v_s)$ be real $p \times d$ matrices with orthonormal columns such that $\Sigma v_j = \lambda_j v_j$ and $\hat\Sigma \hat v_j = \hat\lambda_j \hat v_j$ for $j = r, \dots, s$. Let $\sigma_1 \ge \dots \ge \sigma_d$ be the [singular values](../../../LinearAlgebra/matrix-decompositions/singular-values/singular-values.md) of $\hat V^{\mathsf T} V$ (all in $[0, 1]$), let the principal angles between the column spaces be $\theta_i = \arccos \sigma_i$, and let $\sin\Theta(\hat V, V)$ be the diagonal matrix with entries $\sin\theta_1, \dots, \sin\theta_d$. Then

$$\|\sin\Theta(\hat V, V)\|_F \le \frac{2 \min\bigl(d^{1/2}\|\hat\Sigma - \Sigma\|_{\mathrm{op}},\ \|\hat\Sigma - \Sigma\|_F\bigr)}{\delta},$$

and there is an orthogonal $d \times d$ matrix $\hat O$ with

$$\|\hat V \hat O - V\|_F \le \frac{2^{3/2} \min\bigl(d^{1/2}\|\hat\Sigma - \Sigma\|_{\mathrm{op}},\ \|\hat\Sigma - \Sigma\|_F\bigr)}{\delta}.$$

Here $\|\cdot\|_{\mathrm{op}}$ is the spectral norm and $\|\cdot\|_F$ the Frobenius norm. Only the eigenvalues of $\Sigma$ enter the gap condition, unlike the classical form of the theorem, whose gap separates eigenvalues of $\Sigma$ from those of $\hat\Sigma$. For a single eigenvector, $r = s = j$, it bounds the sine of the angle between $v_j$ and $\hat v_j$ by $2\|\hat\Sigma - \Sigma\|_{\mathrm{op}} / \min(\lambda_{j-1} - \lambda_j, \lambda_j - \lambda_{j+1})$ (Corollary 3 of the preprint). The constants are sharp (Example in Section 2 of the source).

The proof bounds $\|\hat V \Lambda - \Sigma \hat V\|_F$, with $\Lambda = \operatorname{diag}(\lambda_r, \dots, \lambda_s)$, by $2 d^{1/2}\|\hat\Sigma - \Sigma\|_{\mathrm{op}}$ using Weyl's inequality and by $2\|\hat\Sigma - \Sigma\|_F$ using the Hoffman–Wielandt inequality, and bounds it from below by $\delta \|\sin\Theta(\hat V, V)\|_F$ in an eigenbasis of $\Sigma$. For the second bound, a singular value decomposition $\hat O_1^{\mathsf T} \hat V^{\mathsf T} V \hat O_2 = \operatorname{diag}(\cos\theta_1, \dots, \cos\theta_d)$ with orthogonal $\hat O_1, \hat O_2$ and $\hat O = \hat O_1 \hat O_2^{\mathsf T}$ gives $\|\hat V \hat O - V\|_F^2 = 2\sum_j (1 - \cos\theta_j) \le 2\sum_j \sin^2\theta_j = 2\|\sin\Theta(\hat V, V)\|_F^2$.

## Expansion

Statement prerequisites:

- [Singular values of a linear map](../../../LinearAlgebra/matrix-decompositions/singular-values/singular-values.md)

Proof prerequisites:

- [Weyl's perturbation inequality](../../operator-theory/eigenvalue-inequalities/weyl-s-eigenvalue-inequalities/weyl-eigenvalue-perturbation-le.md)
- [Hoffman–Wielandt inequality for Hermitian matrices](../../../LinearAlgebra/positive-definite-matrices/hoffman-wielandt-inequality/hoffman-wielandt-hermitian.md)
- [Spectral theorem for normal matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Real singular value decomposition](../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)

## Related topics

- [Residual bound on the angle to an eigenspace](eigenvector-angle-residual-bound.md): the a posteriori counterpart, from a residual instead of a perturbation.
- [Bauer–Fike theorem](../../operator-theory/eigenvalue-inequalities/bauer-fike-theorem/README.md): perturbation of eigenvalues.
- [Principal component analysis](../../../Probability/linear-models-multivariate/principal-component-analysis/README.md): the statistical use of the theorem, with $\hat\Sigma$ a sample covariance matrix.

## Sources

- Y. Yu, T. Wang and R. J. Samworth, A useful variant of the Davis–Kahan theorem for statisticians, *Biometrika* 102 (2015), 315–323, <https://doi.org/10.1093/biomet/asv008>; preprint arXiv:1405.0680v1 (2014), Section 1 (principal angles, and Theorem 1, the classical form after C. Davis and W. M. Kahan, 1970) and Section 2, Theorem 2, (2)–(3), and Corollary 3 (the case $d = 1$), with the proof of Theorem 2, including (9), in the appendix. <https://arxiv.org/abs/1405.0680>

# Tail effective rank and conditioning for ridge regression

For the sub-Gaussian design $X$ with covariance eigenvalues $\lambda_i$, take $\lambda\in\mathbb R$ and an integer $0\le k<p$. Write $X_{>k}$ for the columns numbered $k+1$ through $p$. Define

$$
A_k=\lambda I_n+X_{>k}X_{>k}^\top,\qquad
S_k=\sum_{i=k+1}^p\lambda_i,\qquad Q_k=\sum_{i=k+1}^p\lambda_i^2,\qquad D_k=\lambda+S_k.
$$

For $\lambda_{k+1}>0$ the shifted effective rank and its ratio to sample size are

$$
r_k(\lambda)=\frac{D_k}{\lambda_{k+1}},\qquad \rho_k=\frac{r_k(\lambda)}{n}.
$$

In particular $r_k(0)$ denotes the unshifted effective rank $r_k(\Sigma)$. For $b>0$, $k^*$ denotes the first index with $\rho_k>b$ when such an index exists.

For $0\le\gamma<1$, $L>0$ and $\delta\ge 0$, the two conditions at the split are:

- $\operatorname{NoncritReg}(k,\gamma)$: $\lambda>-\gamma S_k$.
- $\operatorname{CondNum}(k,\delta,L)$: with probability at least $1-\delta$ over $X$, $A_k$ is positive definite and its largest eigenvalue is at most $L$ times its smallest.

For the signal $\theta^*$ write the two squared norms in the bounds as

$$
T_k=\sum_{i=k+1}^p\lambda_i(\theta_i^*)^2,\qquad
H_k=\sum_{i=1}^k\frac{(\theta_i^*)^2}{\lambda_i}.
$$

The squared head norm $H_k$ is defined for $k=0$ or $\lambda_k>0$; the empty sum gives $H_0=0$.

## Depends on

- [Sub-Gaussian design and noise for overparameterized ridge regression](ridge-design-and-noise.md)
- [Effective rank $r_k$](../eff-rank.md)
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Condition number of a square real matrix](../../../../../LinearAlgebra/matrix-decompositions/condition-numbers-of-sign-matrices/condition-number.md)
- [Eigenvalues of a symmetric matrix in decreasing order](../../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues.md)

## Proof depends on

None.

## Related topics

- [Effective rank $R_k$](../eff-rank-large.md)
- [Benign overfitting of minimum-norm interpolation in linear regression](../benign-overfitting-of-minimum-norm-interpolation-in-linear-r.md)

## Sources

- A. Tsigler and P. L. Bartlett, [*Benign overfitting in ridge regression*](https://jmlr.org/papers/volume24/22-1398/22-1398.pdf), Journal of Machine Learning Research 24(123) (2023), 1–76, §§3.2–3.4, pp. 7, 9–10, (3) and footnote 1; §4, pp. 10–11, assumptions and Theorem 1, (4)–(5); Appendix A.4, p. 33.

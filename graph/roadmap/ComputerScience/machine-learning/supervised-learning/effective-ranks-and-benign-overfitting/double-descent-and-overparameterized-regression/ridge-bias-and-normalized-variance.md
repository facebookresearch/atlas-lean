# Bias and normalized variance of the dual ridge estimate

For the sub-Gaussian design $X$ with covariance $\Sigma$ and signal $\theta^*$, take a real penalty $\lambda$ such that $A=XX^\top+\lambda I_n$ is positive definite. This includes $\lambda=0$ for full row rank and allows $\lambda<0$ when $-\lambda$ is below the smallest eigenvalue of $XX^\top$.

For response $w\in\mathbb R^n$ put $\widehat\theta(w)=X^\top A^{-1}w$. Write $\|u\|_\Sigma^2=u^\top\Sigma u$ for $u\in\mathbb R^p$. At fixed $X$, the squared prediction bias $B$ and the variance factor $V$ are

$$
B=\|\widehat\theta(X\theta^*)-\theta^*\|_\Sigma^2,
\qquad V=\operatorname{tr}(A^{-1}X\Sigma X^\top A^{-1}).
$$

For $v_\varepsilon^2>0$ the noise normalization in this definition is $V=\mathbb E_\varepsilon\|\widehat\theta(\varepsilon)\|_\Sigma^2/v_\varepsilon^2$, with expectation over the noise alone.

## Depends on

- [Sub-Gaussian design and noise for overparameterized ridge regression](ridge-design-and-noise.md)
- [Positive definite matrix](../../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Eigenvalues of a symmetric matrix in decreasing order](../../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues.md)

## Proof depends on

None.

## Related topics

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Push-through identity for ridge regression](../../kernel-ridge-regression-and-gblup/transpose-mul-add-inv-mul-transpose.md)

## Sources

- A. Tsigler and P. L. Bartlett, [*Benign overfitting in ridge regression*](https://jmlr.org/papers/volume24/22-1398/22-1398.pdf), Journal of Machine Learning Research 24(123) (2023), 1–76, §§2.3–2.4, pp. 4–5, (2), and Appendix B, pp. 33–34 (domain of the dual formula and variance normalization).

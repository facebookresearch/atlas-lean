# Sub-Gaussian design and noise for overparameterized ridge regression

Let $1 \le n < p$ be integers. The rows of $X \in \mathbb R^{n\times p}$ are independent copies of $x^\top$, where $x$ is a centered random vector in $\mathbb R^p$. In an orthonormal eigenbasis its covariance is

$$
\Sigma=\mathbb E[xx^\top]=\operatorname{diag}(\lambda_1,\ldots,\lambda_p),
\qquad \lambda_1\ge\cdots\ge\lambda_p\ge 0.
$$

Let $q$ count the positive eigenvalues. On these coordinates the whitened design $Z$ has columns $Z_{\cdot i}=X_{\cdot i}/\sqrt{\lambda_i}$ for $1\le i\le q$. Its rows are independent copies of $z^\top$, with $\mathbb E z=0$, $\mathbb E[zz^\top]=I_q$ and, for a constant $\sigma_x>0$,

$$
\inf\{t>0:\mathbb E\exp(\langle u,z\rangle^2/t^2)\le 2\}\le\sigma_x
\qquad\text{for every unit vector }u\in\mathbb R^q.
$$

Zero padding contributes zero columns to $X$; no inverse is taken on those coordinates. The coordinates within a row need not be independent.

For a fixed $\theta^*\in\mathbb R^p$ the observations are $y=X\theta^*+\varepsilon$. The noise vector $\varepsilon\in\mathbb R^n$ is independent of $X$ and has independent, identically distributed centered entries of finite variance $v_\varepsilon^2$.

## Depends on

- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Covariance matrix of a random vector](../../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Eigenvalues of a symmetric matrix in decreasing order](../../../../../Probability/linear-models-multivariate/principal-component-analysis/ordered-eigenvalues.md)
- [`ν`-sub-Gaussian random vector](../../../../../Biology/bioinformatics/statistical-models-of-genomic-data/confounded-exponential-family-glms/is-sub-gaussian-vector.md)

## Proof depends on

None.

## Sources

- A. Tsigler and P. L. Bartlett, [*Benign overfitting in ridge regression*](https://jmlr.org/papers/volume24/22-1398/22-1398.pdf), Journal of Machine Learning Research 24(123) (2023), 1–76, §§2.1–2.2, pp. 3–4, (1); §3.3, p. 9 (zero padding and coordinate dependence); Appendix A.1–A.3, p. 32 (norm and whitening); Appendix G.1–G.2, p. 54 (independence of noise and design).

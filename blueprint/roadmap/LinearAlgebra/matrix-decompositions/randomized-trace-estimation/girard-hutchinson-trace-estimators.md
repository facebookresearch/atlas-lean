# Unbiasedness and variance of the Girard–Hutchinson trace estimators

Let $A = (a_{ij})$ be a real symmetric $n \times n$ matrix and let $\omega$ be a random vector in $\mathbb{R}^n$ that is isotropic, $\mathbb{E}[\omega\omega^{\mathsf T}] = I$. Then $X = \omega^{\mathsf T} A \omega$ is an unbiased estimator of the trace, $\mathbb{E} X = \operatorname{tr} A$, and the average $\bar X_k = \frac1k \sum_{i=1}^k X_i$ of $k$ independent copies satisfies $\mathbb{E}\bar X_k = \operatorname{tr} A$ and, when $\operatorname{Var} X < \infty$, $\operatorname{Var}\bar X_k = \operatorname{Var} X / k$. Moreover:

1. (Girard) if $\omega$ is standard normal, $\omega \sim N(0, I)$, then $\operatorname{Var} X = 2\|A\|_F^2 = 2\sum_{i,j} a_{ij}^2$;
2. (Hutchinson) if the coordinates of $\omega$ are independent and uniform on $\{\pm 1\}$, then $\operatorname{Var} X = 2\sum_{i \ne j} a_{ij}^2 = 4\sum_{i<j} a_{ij}^2$;
3. if the coordinates of $\omega$ are independent with mean $0$, variance $1$ and finite fourth moment, then $\operatorname{Var} X = 2\sum_{i \ne j} a_{ij}^2 + \sum_i a_{ii}^2\,(\mathbb{E}\omega_i^4 - 1)$, which is at least the value in 2, since $\mathbb{E}\omega_i^4 \ge (\mathbb{E}\omega_i^2)^2 = 1$; so among such vectors the Rademacher vector gives the least variance.

For $A$ positive semidefinite and nonzero both variances, after averaging, are at most $\frac{2}{k}\|A\|_2 \operatorname{tr} A$, so by Chebyshev's inequality $\Pr\bigl(|\bar X_k - \operatorname{tr} A| \ge t \operatorname{tr} A\bigr) \le 2/(k\, r\, t^2)$ for $t > 0$, where $r = \operatorname{tr} A / \|A\|_2 \ge 1$ is the intrinsic dimension of $A$: the estimate is relatively most accurate for matrices with many eigenvalues comparable to the largest. Each sample needs one product of $A$ with a vector, which is what makes the estimators useful for matrices available only through such products.

Proof: $\mathbb{E}\,\omega^{\mathsf T} A\omega = \mathbb{E}\operatorname{tr}(A\omega\omega^{\mathsf T}) = \operatorname{tr} A$ by linearity and cyclicity of the trace, and independence gives the variance of the average. For 3, expand $X = \sum_{i,j} a_{ij}\omega_i\omega_j$; with independent centred coordinates of unit variance the only nonzero covariances are $\operatorname{Cov}(\omega_i\omega_j, \omega_i\omega_j) = \operatorname{Cov}(\omega_i\omega_j, \omega_j\omega_i) = 1$ for $i \ne j$ and $\operatorname{Var}(\omega_i^2) = \mathbb{E}\omega_i^4 - 1$; symmetry of $A$ gives the formula. Items 1 and 2 are the cases $\mathbb{E}\omega_i^4 = 3$ and $\mathbb{E}\omega_i^4 = 1$.

## Proof depends on

- [Chebyshev's inequality](../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Related topics

- [Randomized range finder](../randomized-range-finder/README.md)
- [Randomized Kaczmarz method](../randomized-kaczmarz-method/README.md)
- [Matrix concentration inequalities](../../../Probability/concentration-inequalities/matrix-concentration-inequalities/README.md): sharper tail bounds for randomized matrix algorithms.

## Sources

- P.-G. Martinsson and J. A. Tropp, Randomized numerical linear algebra: foundations and algorithms, *Acta Numerica* 29 (2020), 403–572, <https://doi.org/10.1017/S0962492920000021>; preprint arXiv:2002.01387v3 (2021), Section 4, Trace estimation by sampling: Section 4.2, (4.1)–(4.3), Algorithm 1, Example 4.1 (Girard), Example 4.2 (Hutchinson, the minimum-variance estimator among isotropic vectors with independent coordinates), and Section 4.3, (4.4) and Example 4.4 (the relative error bound through the intrinsic dimension (2.1)). <https://arxiv.org/abs/2002.01387>
- MIT 18.335J/6.7310J, *Introduction to Numerical Methods*, Fall 2025, Lecture 22: randomized numerical linear algebra, stochastic trace estimation. <https://github.com/mitmath/18335/blob/b04d12e294ea84895413e7d096eb7c72ea8b912d/README.md>

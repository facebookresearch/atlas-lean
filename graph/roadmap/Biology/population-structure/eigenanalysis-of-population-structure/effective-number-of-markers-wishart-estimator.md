# Method-of-moments estimator for effective number of markers in a Wishart matrix

Let $m$ and $n$ be natural numbers and let $M \in \mathbb{R}^{m \times n}$ be a sample. Write $X = M M^\top$ for its uncentred,
unnormalised [Gram matrix](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/gram.md), and

$$L_1 = \operatorname{tr}(X), \qquad L_2 = \operatorname{tr}(X^2), \qquad D = m L_2 - L_1^2 ;$$

$L_1$ and $L_2$ are the first and second power sums of the eigenvalues of $X$, counted with multiplicity
([trace power sums](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/trace-power-sums.md)), and $D$ is
the [dispersion](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/dispersion.md) of the sample. If
$D > 0$, then $L_1 > 0$, the [effective count](effective-count.md) and the [fitted variance](fitted-variance.md)

$$\hat n = \frac{(m + 2) L_1^2}{m L_2 - L_1^2}, \qquad \hat\sigma^2 = \frac{L_1}{m \hat n}$$

are positive, and for all real numbers $r$ and $u$

$$\Bigl( r > 0, \quad L_1 = m r u, \quad 2 L_2 + L_1^2 = m (m + 2)\, r (r + 2)\, u^2 \Bigr) \iff \bigl( r = \hat n \text{ and } u = \hat\sigma^2 \bigr).$$

So $(\hat n, \hat\sigma^2)$ is the unique solution with a positive first coordinate of the two moment equations, in which the real
number $r$ takes the place of the number of columns and $u$ that of the entry variance.

## Related topics

- [Trace moments](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/trace-moments.md): for $M$ with independent centred normal entries of variance $v \ge 0$ and a natural number $n$ of columns, the expectations of $L_1$, $L_2$, $L_1^2$ and $2L_2+L_1^2$ are $mnv$, $mn(m+n+1)v^2$, $mn(mn+2)v^2$ and $m(m+2)n(n+2)v^2$. The fit evaluates the moment polynomials at real parameters, not at a Gaussian matrix law with a real number of columns.
- [Dispersion and scalar Gram matrices](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/dispersion-spec.md): every sample has $D\ge0$, with equality exactly when $X$ is scalar.
- [One row](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/dispersion-one-row.md): $D=0$ when $m=1$.
- [Zero variance](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/ae-zero-of-zero-variance.md): under the centred Gaussian product law with $v=0$, $M=0$ and $D=0$ almost surely.
- [Positive dispersion](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/ae-dispersion-pos.md): under that law with $v>0$, $m\ge2$ and $n\ge1$, $D>0$ almost surely.

## Sources

- N. Patterson, A. L. Price, and D. Reich, "Population Structure and Eigenanalysis", PLOS Genetics 2 (2006), e190, <https://doi.org/10.1371/journal.pgen.0020190> (PMC1713260). (Theorem 1 and Eqs. 23–26, which fit $L_1$ and $2L_2 + L_1^2$.)

# Method-of-moments estimator for effective number of markers in a Wishart matrix

Let $m,n$ be nonnegative integers and $M$ a real $m \times n$ matrix. For the uncentred Gram matrix
$X = M M^\top$, write $L_1 = \operatorname{tr}(X)$ and $L_2 = \operatorname{tr}(X^2)$ for the
[first two eigenvalue power sums](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/trace-power-sums.md).

Suppose $m L_2 > L_1^2$. Then $L_1$, the [effective number of markers](effective-count.md) $\hat n$
and the [fitted entry variance](fitted-variance.md) $\hat\sigma^2$ are all strictly positive, where

$$\hat n = \frac{(m + 2) L_1^2}{m L_2 - L_1^2}, \qquad \hat\sigma^2 = \frac{L_1}{m \hat n}.$$

Among real pairs $(r,u)$ with $r > 0$, the unique solution of the moment equations

$$L_1 = m r u, \qquad 2 L_2 + L_1^2 = m (m + 2)\, r (r + 2)\, u^2$$

is $(r,u) = (\hat n,\hat\sigma^2)$.

## Background

- For [independent centred Gaussian entries](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/matrix-law.md) of variance $\sigma^2 \ge 0$, see the [trace moments](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/trace-moments.md) of $L_1$, $L_2$, $L_1^2$ and $2 L_2 + L_1^2$. The fit uses the first and last of these means with $r$ in place of $n$ and $u$ in place of $\sigma^2$.
- For the dispersion $m L_2 - L_1^2$, see [nonnegativity and the scalar-matrix equality case](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/dispersion-spec.md) for arbitrary $M$. Under the Gaussian law with $\sigma^2 > 0$, $m \ge 2$ and $n \ge 1$, see [almost-sure positivity](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/ae-dispersion-pos.md).
- With no rows both traces are empty sums. See also the cases of [one row](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/dispersion-one-row.md), [no columns](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/dispersion-no-columns.md) and [zero variance](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/ae-zero-of-zero-variance.md).
- Related Gaussian moments: [diagonal means of $X$](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/integral-gram-diag.md) and [second moments of its entries](../../../Probability/linear-models-multivariate/finite-real-wishart-matrices/integral-gram-entry-sq.md). See also the [law of a squared standard normal](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/gaussian-real-map-sq.md).

## Sources

- N. Patterson, A. L. Price, and D. Reich, "Population Structure and Eigenanalysis", PLOS Genetics 2 (2006), e190, <https://doi.org/10.1371/journal.pgen.0020190> (PMC1713260). (Theorem 1 and Eqs. 23–26, which fit $L_1$ and $2L_2 + L_1^2$.)

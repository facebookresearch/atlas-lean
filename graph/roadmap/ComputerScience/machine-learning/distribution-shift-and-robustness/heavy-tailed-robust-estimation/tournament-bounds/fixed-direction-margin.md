# A block margin in a fixed direction

Let $d,m,k$ be positive integers. Sample $mk$ independent copies of a
random vector in $\mathbb R^d$ with mean $\mu$ and finite covariance
matrix $\Sigma$. Fix a partition into $k$ blocks of size $m$ and let
$Z_j$ be the arithmetic mean on block $j$. Write $\lambda$ for the
largest eigenvalue of $\Sigma$.

Fix $v\in\mathbb R^d$ before sampling, with $r=\|v\|_2$ satisfying
$r\ge 4\sqrt{10\lambda/m}$. Define the set of indices

$$
J(v)=\{j\in\{1,\ldots,k\}:\langle Z_j-\mu,v\rangle\le r^2/4\}.
$$

For each $j$, $\mathbb P(j\in J(v))\ge 9/10$, and

$$
\mathbb P\bigl(|J(v)|\ge 4k/5\bigr)\ge 1-\exp(-k/50).
$$

## Depends on

- [Mean Vector](../../../../../Probability/moments/variances-and-covariances/covariance-matrices/mean-vector.md)
- [Covariance matrix of a random vector](../../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

- [Variance of a linear combination as a quadratic form](../../../../../Biology/statistical-genetics/ld-score-regression-and-summary-statistics/ld-score-regression/variance-fun-sum-mul-eq.md)
- [Variance of a sum of uncorrelated variables with equal variance](../../../../../Probability/moments/variances-and-covariances/variance-sum-eq-card-mul-of-uncorrelated.md)
- [Chebyshev's inequality](../../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Lower-tail Hoeffding inequality for averages](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-avg-sub-le-neg-le.md)

## Sources

- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, [arXiv:1906.04280v1](https://arxiv.org/abs/1906.04280v1) (2019), §3.4, p. 24 for the blocks and proof of Lemma 1, p. 27, (3.6), (3.7) and the following Hoeffding bound for the two probabilities.

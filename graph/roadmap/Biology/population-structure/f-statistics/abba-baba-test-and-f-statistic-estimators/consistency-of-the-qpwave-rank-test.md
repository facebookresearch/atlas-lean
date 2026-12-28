# The qpWave rank test detects a larger rank

Let $L_0,\dots,L_a$ be left populations and $R_0,\dots,R_b$ right populations, $a,b\ge1$, and let $F=\bigl(f_4(L_i,L_0;R_j,R_0)\bigr)_{1\le i\le a,\,1\le j\le b}$ be the [qpWave matrix](f4-matrix.md). Let $X_1,X_2,\dots$ be independent, identically distributed random $a\times b$ matrices with square-integrable entries and $\mathbb E X_1=F$, where $X_m$ stands for the estimate of $F$ from the $m$-th block of loci. Assume that $V=\operatorname{Cov}(\operatorname{vec}X_1)$ is positive definite.

For $B\ge2$ blocks let $\hat F_B=\frac1B\sum_{m\le B}X_m$, let $J_B$ be the [delete-one jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov.md) of $\operatorname{vec}X_1,\dots,\operatorname{vec}X_B$, and for an integer $0\le k<\min(a,b)$ put

$$
T_B=\min_{\operatorname{rank}G\le k}\operatorname{vec}(\hat F_B-G)^{\mathsf T}J_B^{-1}\operatorname{vec}(\hat F_B-G),
$$

with $J_B^{-1}$ replaced by the identity matrix when $J_B$ is singular.

If $\operatorname{rank}F>k$, then almost surely

$$
\frac{T_B}{B}\longrightarrow\min_{\operatorname{rank}G\le k}\operatorname{vec}(F-G)^{\mathsf T}V^{-1}\operatorname{vec}(F-G)>0\qquad(B\to\infty),
$$

so $T_B\to\infty$ almost surely. In particular, for every fixed threshold $q$ the probability of $T_B>q$ tends to $1$: a test of $\operatorname{rank}F\le k$ that rejects for $T_B>q$ is consistent against every $F$ of rank larger than $k$.

## Depends on

- [qpWave matrix of f4-statistics](f4-matrix.md)
- [Delete-one jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov.md)

## Proof depends on

- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md), for each entry of $\hat F_B$.
- [Strong consistency of the scaled block jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md)

## Expansion

A good expansion shows that the minimum over the closed set of matrices of rank at most $k$ is attained and depends continuously on the pair formed by the matrix and the positive definite weight.

## Related results

- [Chi-square limit of the qpWave rank statistic for independent blocks](chi-square-limit-of-the-qpwave-rank-statistic.md), for $\operatorname{rank}F=k$.

## Sources

- ATLAS, [qpWave matrix of f4-statistics](f4-matrix.md) and [Asymptotic chi-square for minimum-distance rank statistics (assembly)](../rank-of-the-f4-matrix-of-left-and-right-populati/asymptotic-chi-square-for-minimum-distance-rank.md), for the matrix and the statistic only. The limit is derived here.

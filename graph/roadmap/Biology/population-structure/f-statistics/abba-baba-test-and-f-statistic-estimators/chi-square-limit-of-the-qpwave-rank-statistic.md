# Chi-square limit of the qpWave rank statistic for independent blocks

Let $L_0,\dots,L_a$ be left populations and $R_0,\dots,R_b$ right populations, $a,b\ge1$, and let $F=\bigl(f_4(L_i,L_0;R_j,R_0)\bigr)_{1\le i\le a,\,1\le j\le b}$ be the [qpWave matrix](f4-matrix.md). Let $X_1,X_2,\dots$ be independent, identically distributed random $a\times b$ matrices with square-integrable entries and $\mathbb E X_1=F$, where $X_m$ stands for the estimate of $F$ from the $m$-th block of loci. Assume that $V=\operatorname{Cov}(\operatorname{vec}X_1)$ is positive definite.

For $B\ge2$ blocks let $\hat F_B=\frac1B\sum_{m\le B}X_m$, let $J_B$ be the [delete-one jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov.md) of $\operatorname{vec}X_1,\dots,\operatorname{vec}X_B$, and for an integer $0\le k<\min(a,b)$ put

$$
T_B=\min_{\operatorname{rank}G\le k}\operatorname{vec}(\hat F_B-G)^{\mathsf T}J_B^{-1}\operatorname{vec}(\hat F_B-G),
$$

with $J_B^{-1}$ replaced by the identity matrix when $J_B$ is singular.

If $\operatorname{rank}F=k$ exactly, then $T_B$ converges in distribution, as $B\to\infty$, to the chi-square law with $(a-k)(b-k)$ degrees of freedom. With $|L|=a+1$ left and $|R|=b+1$ right populations this number is $(|L|-1-k)(|R|-1-k)$. Consequently the test that rejects $\operatorname{rank}F\le k$ when $T_B$ exceeds the $1-\alpha$ quantile of this law, $0<\alpha<1$, has rejection probability tending to $\alpha$ when $\operatorname{rank}F=k$.

The statement is asymptotic. If $X_1$ takes only finitely many values, then for every $B$ the law of $T_B$ has finite support and is not a chi-square law. Nothing is asserted when $\operatorname{rank}F<k$ or when the blocks are dependent.

## Depends on

- [qpWave matrix of f4-statistics](f4-matrix.md)
- [Delete-one jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/jack-cov.md)
- [Chi-square distribution](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Asymptotic chi-square for minimum-distance rank statistics (assembly)](../rank-of-the-f4-matrix-of-left-and-right-populati/asymptotic-chi-square-for-minimum-distance-rank.md)
- [Multivariate central limit theorem with a constructed limit](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/exists-tendsto-in-distribution-inv-sqrt.md)
- [Strong consistency of the scaled block jackknife covariance](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/jackknife-covariance-estimation/ae-tendsto-card-smul-jack-cov.md)

## Expansion

- Find the locators in the two cited works for the qpWave statistic and its degrees of freedom, and compare the statistic implemented there with $T_B$.
- A good expansion identifies $T_B$ with the minimum-distance statistic for the scaled covariance $BJ_B$ and then checks the hypotheses of the chi-square theorem one at a time.

## Related results

- [qpWave rank bound](rank-f4-matrix-le.md): if every left population is an affine combination of $k+1$ sources, then $\operatorname{rank}F\le k$.
- [The qpWave rank test detects a larger rank](consistency-of-the-qpwave-rank-test.md)

## Remarks

The source's claims beyond the statement above. Harney, Patterson, Reich and Wakeley (2021) advise against choosing among qpAdm models by the size of their P-values (not read; unverified).

## Sources

- ATLAS, [Asymptotic chi-square for minimum-distance rank statistics (assembly)](../rank-of-the-f4-matrix-of-left-and-right-populati/asymptotic-chi-square-for-minimum-distance-rank.md), for the statistic only. The limit for independent blocks is derived here.
- E. Harney, N. Patterson, D. Reich and J. Wakeley, *Assessing the performance of qpAdm: a statistical tool for studying population admixture*, Genetics 217 (2021), iyaa045, <https://pmc.ncbi.nlm.nih.gov/articles/PMC8049561/> (not read; unverified), for the use of rank tests and P-values in qpAdm only.
- D. Reich et al., *Reconstructing Native American population history*, Nature 488 (2012), 370–374, <https://ui.adsabs.harvard.edu/abs/2012Natur.488..370R> (not read; unverified), for the origin of the qpWave rank test only.

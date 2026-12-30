# Consistency of the pooled allele frequency and score variance under inbreeding

Let $0<p<1$, $q=1-p$ and $0\le F\le1$, and let $X_1,X_2,\dots$ be independent random variables with the same law

$$
\Pr(X_i=0)=q^2+Fpq,\qquad\Pr(X_i=1)=2pq(1-F),\qquad\Pr(X_i=2)=p^2+Fpq .
$$

For the first $N$ of them let $\bar X$ be the mean, $\hat p_N=\bar X/2$ and $v_N=N^{-1}\sum_{i\le N}(X_i-\bar X)^2$. Then, almost surely as $N\to\infty$,

$$
\hat p_N\to p,\qquad v_N\to2pq(1+F),\qquad\frac{v_N}{2\hat p_N(1-\hat p_N)}\to1+F,
$$

where $0<\hat p_N<1$ for all large $N$.

So the empirical variance $v_N$ of the genotype scores is consistent for every $F$. The variance $2\hat p_N(1-\hat p_N)$ that a test on allele counts uses tends to $2pq$. For $F>0$ this is strictly smaller than the variance $2pq(1+F)$ of the scores; for $F=0$ the two limits agree.

## Depends on

- [Genotype frequencies of an inbred individual](../../../population-genetics/inbreeding-and-regular-systems-of-mating/genotype-frequencies-under-inbreeding.md)

## Proof depends on

- [Allele-count moment identities under inbreeding](allele-count-moment-identities-under-inbreeding.md), for the mean and the variance of $X_i$
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md), for $X_i$ and for $X_i^2$

## Expansion

The proof writes $v_N$ as the mean of the squares minus the square of the mean. No further steps need pages.

## Sources

- P. D. Sasieni, [*From genotypes to genes: doubling the sample size*](https://doi.org/10.2307/2533494), Biometrics 53 (1997), 1253–1261 (not read; unverified), for the role of the two variances, as background.

The statement and its proof are derived here.

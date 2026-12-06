# Rarefaction of species richness

Richness counts the distinct species labels present in a survey. Rarefaction asks how that count changes with the number of individuals retained. The first page below takes an expectation over independent labels and a uniform subsample at one survey occasion. The second differentiates in time an expectation under a random-count model; it is not a difference of observed counts. Richness is different from **coverage**, which assigns probability mass to the labels seen, not one unit to each label.

- [Expected richness lost when a sample is reduced](expected-rarefied-richness-and-sample-coverage.md)
- [Richness](richness.md)
- [Expected Richness](expected-richness.md)
- [Singleton Weight](singleton-weight.md)
- [Change in expected richness under Poisson sampling](decomposition-of-temporal-richness-change.md)

## What does a coverage estimate measure?

Given $n\ge1$ independent species labels, let $s_1$ be the observed number of species seen exactly once. The Good–Turing coverage statistic is $1-s_1/n$. Its expectation is the chance that draw $n$ repeats a label from the **preceding $n-1$ draws**. This follows from the [Good–Turing identity for missing mass](../../../../../Probability/statistical-estimation/capture-recapture-and-species-richness/good-turing/expect-missing-mass.md) with sample size $n-1$. It is not an identity for the actual mass of the labels present after seeing all $n$ draws.

For example, with two equally likely species and $n=2$, the second draw repeats the first with probability $1/2$. A third draw repeats one of the first two with probability $3/4$. Confusing the two questions changes the target even with fixed, known species probabilities.

## Common size and common coverage

Rarefaction compares occasions $t=1,2,\ldots$ whose pooled samples hold $n_t$ individuals. Size-based rarefaction counts species in a subsample of the common size $n^*=\min_t n_t$, the same at every occasion. Coverage-based rarefaction fixes a common coverage $q$ instead, so the subsample size can differ between occasions. At occasion $t$, write $C_t(n)=1-\sum_i p_{it}(1-p_{it})^{n-1}$ for the coverage at sample size $n$. With at least two species, all of positive relative abundance, $C_t(n+1)-C_t(n)=\sum_i p_{it}^2(1-p_{it})^{n-1}>0$, so $C_t$ strictly increases in $n\ge1$. A target $q$ is exactly attainable by rarefaction at occasion $t$ only when $q=C_t(n)$ for an integer $1\le n\le n_t$; strict increase makes that size unique. An attainable target at one occasion need not be attainable at another. Using a continuous inverse and rounding down, as in the source, need not produce exact equality at the rounded integer.

Source: H. Shimadzu, [“On species richness and rarefaction”](https://doi.org/10.1007/s00285-018-1255-5), *Journal of Mathematical Biology* 77 (2018). Example 2 and equation (12) give the coverage convention and its singleton estimator. Under “Rarefaction techniques,” the definitions of size-based and coverage-based rarefaction and Table 1 give the two standardizations; the source writes the coverage-based size as $\lfloor C^{-1}(q)\rfloor$. Corollaries 1–2, equations (16)–(17), give approximate time derivatives of the two rarefied richness indices under a Poisson approximation, treating integer sample sizes as differentiable; they are not exact identities.

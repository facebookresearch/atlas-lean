# Rarefaction of species richness

Richness counts the distinct species labels present in a survey. Rarefaction asks how that count changes with the number of individuals retained. It is different from **coverage**, which assigns probability mass to the labels seen, not one unit to each label.

- [Expected richness lost when a sample is reduced](expected-rarefied-richness-and-sample-coverage.md): an expectation over independent labels and a uniform subsample, at one survey occasion.
- [Change in expected richness under Poisson sampling](decomposition-of-temporal-richness-change.md): a derivative with respect to time of an expectation under a random-count model, not a finite difference of observed counts.

## What does a coverage estimate measure?

Given $n\ge1$ independent species labels, let $s_1$ be the observed number of species seen exactly once. The Good–Turing coverage statistic is $1-s_1/n$. Its expectation is the chance that draw $n$ repeats a label from the **preceding $n-1$ draws**. This follows from the [Good–Turing identity for missing mass](../../../../../Probability/statistical-estimation/capture-recapture-and-species-richness/good-turing/expect-missing-mass.md) with sample size $n-1$. It is not an identity for the actual mass of the labels present after seeing all $n$ draws.

For example, with two equally likely species and $n=2$, the second draw repeats the first with probability $1/2$. A third draw repeats one of the first two with probability $3/4$. Confusing the two questions changes the target even with fixed, known species probabilities.

Source: H. Shimadzu, [“On species richness and rarefaction”](https://doi.org/10.1007/s00285-018-1255-5), *Journal of Mathematical Biology* 77 (2018), Example 2 and equation (12), for the coverage convention and its singleton estimator. Corollaries 1–2, equations (16)–(17), compare two approximate standardizations; neither is an exact identity for the gradient of an integer observed sample size.

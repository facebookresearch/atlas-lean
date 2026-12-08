# Impossibility of unbiased fixed-size prediction

This page asks a question about a sample of predetermined size from an urn. Can a non-randomized algorithm predict, conditionally unbiasedly, the fraction of the urn that belongs to colours not yet seen? It asks the same about any continuous one-to-one transform of that fraction.

**Setting.** An environment is an urn with countably many colours (species), colour $i$ having relative abundance $p_i > 0$, $\sum_i p_i = 1$; balls are drawn independently with replacement. Fix a predetermined sample size $n$ and let $X_1, \dots, X_n$ be the colours of the first $n$ draws. Let $C$ be the set of colours observed among them and $\theta = \sum_{i \notin C} p_i$ the **uncovered probability**, the fraction of the environment belonging to unsampled colours. A predictor based on $(X_1, \dots, X_n)$ predicts $f(\theta)$ **conditionally unbiasedly** when its expected value, conditionally on the set $C$ of observed colours, equals $f(\theta)$. An algorithm is **non-randomized** when its output is a function of the sample $(X_1, \dots, X_n)$ alone. The urn has a **known number of equally abundant colours** when it has a known finite number $m$ of colours, each with $p_i = 1/m$.

**Theorem.** For any predetermined sample size $n$ and any continuous one-to-one $f : [0,1] \to [-\infty, \infty]$, a non-randomized algorithm based on the sample $(X_1, \dots, X_n)$ predicts $f(\theta)$ conditionally unbiasedly if and only if the urn has a known number of equally abundant colours. Outside the known equally abundant case, conditionally unbiased prediction of $\theta$ by a non-randomized algorithm cannot use a predetermined sample size.

## Depends on

None.

## Proof depends on

None.

## Expansion

Without Poissonization, the counts of different colours in a fixed-size sample are multinomially dependent, which is what blocks unbiased prediction of $\theta$.

## Sources

- M. E. Lladser, R. Gouet, J. Reeder, "Extrapolation of urn models via poissonization: accurate measurements of the microbial unknown", PLoS ONE 6(6): e21105 (2011), Theorem 1, <https://doi.org/10.1371/journal.pone.0021105>, PMCID PMC3125174.

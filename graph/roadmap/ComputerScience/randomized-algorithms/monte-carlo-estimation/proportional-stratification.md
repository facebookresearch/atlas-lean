# Proportional stratification does not increase variance at equal sample size

Let $\mu$ be the probability law of $X$ on a measurable space, and let $f$ be a real function in $L^2(\mu)$, that is, $\mu$-almost everywhere measurable and square-integrable with respect to $\mu$. Let finitely many measurable, pairwise disjoint strata cover the space up to a $\mu$-null set, with probabilities $\omega_1, \dots, \omega_J > 0$. Let $n \ge 1$ be such that every $n_j = n\omega_j$ is an integer (proportional allocation). Draw $n_j$ samples in stratum $j$ from the conditional law of $X$ given stratum $j$, all of them independent, and let $\hat\mu_j$ be the mean of $f$ over the draws in stratum $j$. Then the stratified estimator $\sum_j \omega_j\hat\mu_j$ has variance at most the variance of plain Monte Carlo, the mean of $f$ over $n$ independent draws of $X$.

## Remarks

Plain Monte Carlo with $n$ independent draws has variance $\sigma^2/n$, where $\sigma^2 = \operatorname{Var} f(X)$ ([Variance of the sample mean](../../../Probability/laws-of-large-numbers/variance-sample-mean.md)).

## Sources

- A. B. Owen, *Monte Carlo Theory, Methods and Examples*, chapter 8 "Variance reduction", <https://artowen.su.domains/mc/>, §8.4 (formulas (8.9), (8.13)–(8.14))

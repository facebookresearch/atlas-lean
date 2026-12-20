# The confidence-posterior median estimator is median conservative

Let $N$ be a number of
features, $\pi_0 \in [0,1]$ the probability that a feature's null hypothesis is true, and
$\Pi_0, \Pi_1 \in [0,1]$ the probabilities that its test statistic lies in a rejection region when
its null hypothesis is true and when it is false. Let $\Pi = \pi_0 \Pi_0 + (1 - \pi_0) \Pi_1$, and
let $\Phi = \pi_0 \Pi_0 / \Pi$ be the nonlocal false discovery rate, with $\Phi = 0$ when $\Pi = 0$.
If the number $X$ of statistics in the region has the binomial law with parameters $N$ and $\Pi$,
then

$$\Pr\bigl(\tilde\Phi_1(X) \ge \Phi\bigr) \ge \tfrac12,$$

where $\tilde\Phi_1$ is the confidence-posterior median estimate with $C = 1$
(`confidencePosteriorMedian`). This holds for every $N$, $N = 0$ included.

## Sources

- derived here, for Proposition 1 of D. R. Bickel, *Statistical Applications in Genetics and Molecular Biology* 12(4) (2013) (not read); read as arXiv:1106.4490v1, Section 2.

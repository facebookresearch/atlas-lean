# Asymptotic width of pooled prevalence interval

This page is about the precision of the pooled-testing estimate of a prevalence with perfect tests. It asks how the width of the confidence interval for the prevalence behaves when the number of tests grows while the pool size stays fixed.

**Perfect tests.** Sample $nN$ individuals at random from a population with unknown prevalence $p \in (0,1)$ and form $n$ pools of size $N$. Let $X_i^{(N)} = 1$ if pool $i$ tests positive, i.e. contains at least one infected individual, and $X_i^{(N)} = 0$ otherwise, so the $X_i^{(N)}$ are i.i.d. Bernoulli with parameter $1 - (1-p)^N$, and let $\bar X_n^{(N)} = \frac1n\sum_{i=1}^n X_i^{(N)}$. For $\alpha \in (0,1)$, let $q_\alpha$ be the standard normal quantile of order $1 - \alpha/2$. The prevalence is estimated by $\hat p = 1 - (1 - \bar X_n^{(N)})^{1/N}$ with the asymptotic $(1-\alpha)$ confidence interval

$$
\mathrm{CI}_{1-\alpha}(p) = \left[\hat p \pm \frac{q_\alpha (1 - \bar X_n^{(N)})^{1/N - 1}\sqrt{\bar X_n^{(N)}(1 - \bar X_n^{(N)})}}{\sqrt n\, N}\right],
$$

so the interval width is

$$
w_n = \frac{2q_\alpha (1 - \bar X_n^{(N)})^{1/N - 1}\sqrt{\bar X_n^{(N)}(1 - \bar X_n^{(N)})}}{\sqrt n\, N}.
$$

Here $N$ and $p$ are fixed, and a sequence $a_n$ is asymptotic to a sequence $b_n$ when $a_n / b_n \to 1$ as $n \to \infty$.

**Proposition.** Almost surely the interval width is asymptotic to

$$
\frac{2q_\alpha}{\sqrt n}\,\frac{1-p}{N}\sqrt{\frac{1 - (1-p)^N}{(1-p)^N}} .
$$

## Proof sketch

By the strong law of large numbers, $\bar X_n^{(N)} \to 1 - (1-p)^N$ almost surely, so $1 - \bar X_n^{(N)} \to (1-p)^N$. By continuity, $(1 - \bar X_n^{(N)})^{1/N - 1}\sqrt{\bar X_n^{(N)}(1 - \bar X_n^{(N)})}$ tends almost surely to $(1-p)^{1-N}\sqrt{(1-(1-p)^N)(1-p)^N} = (1-p)\sqrt{(1-(1-p)^N)/(1-p)^N}$, which is positive, and this gives the stated equivalence.

## Sources

- Vincent Brault, Bastien Mallein and Jean-François Rupprecht, "Group testing as a strategy for COVID-19 epidemiological monitoring and community surveillance", *PLOS Computational Biology* 17 (2021), e1008726, <https://doi.org/10.1371/journal.pcbi.1008726>. Preprint version: arXiv:2005.06776 (2020), Section I, Remark 1, Eq. (widthEquivalent), <https://doi.org/10.48550/arXiv.2005.06776>.

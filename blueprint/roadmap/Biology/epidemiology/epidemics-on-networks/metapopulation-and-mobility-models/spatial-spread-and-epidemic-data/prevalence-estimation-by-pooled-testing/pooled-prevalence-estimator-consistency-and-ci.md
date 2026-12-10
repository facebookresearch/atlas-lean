# Pooled prevalence estimator: consistency and CI

This page is about measuring the prevalence of an infection in a population by testing pooled samples with perfect tests. It asks how to turn the fraction of positive pools into an estimator of the prevalence, and how to attach a confidence interval to it.

**Perfect tests.** Sample $nN$ individuals at random from a population with unknown prevalence $p \in (0,1)$ and form $n$ pools of size $N$. Let $X_i^{(N)} = 1$ if pool $i$ tests positive, i.e. contains at least one infected individual, and $X_i^{(N)} = 0$ otherwise, so the $X_i^{(N)}$ are i.i.d. Bernoulli with parameter $1 - (1-p)^N$, and let $\bar X_n^{(N)} = \frac1n\sum_{i=1}^n X_i^{(N)}$. For $\alpha \in (0,1)$, let $q_\alpha$ be the standard normal quantile of order $1 - \alpha/2$.

**Lemma.** $\hat p = 1 - (1 - \bar X_n^{(N)})^{1/N}$ is a strongly consistent and asymptotically normal estimator of $p$, and an asymptotic $(1-\alpha)$ confidence interval is

$$
\mathrm{CI}_{1-\alpha}(p) = \left[\hat p \pm \frac{q_\alpha (1 - \bar X_n^{(N)})^{1/N - 1}\sqrt{\bar X_n^{(N)}(1 - \bar X_n^{(N)})}}{\sqrt n\, N}\right].
$$

## Proof sketch

$\bar X_n^{(N)}$ is the empirical mean of a Bernoulli sample with mean $f(p) = 1 - (1-p)^N$, so it is strongly consistent and asymptotically normal for $f(p)$. Since $f^{-1}(x) = 1 - (1-x)^{1/N}$ is $C^1$ on $[0,1)$, the delta method and Slutsky's lemma transfer these properties to $\hat p = f^{-1}(\bar X_n^{(N)})$, with asymptotic standard deviation $(f^{-1})'(f(p))\sqrt{f(p)(1-f(p))/n}$, and this gives the interval.

## Sources

- Vincent Brault, Bastien Mallein and Jean-François Rupprecht, "Group testing as a strategy for COVID-19 epidemiological monitoring and community surveillance", *PLOS Computational Biology* 17 (2021), e1008726, <https://doi.org/10.1371/journal.pcbi.1008726>. Preprint version: arXiv:2005.06776 (2020), Section I, Lemma 1, <https://doi.org/10.48550/arXiv.2005.06776>.

# Dilution-corrected pooled prevalence interval

This page is about measuring prevalence by pooled RT-qPCR testing when dilution in a pool causes false negatives. It asks how to correct the pooled prevalence estimator and its confidence interval for a known rate at which infected samples in a pool are missed.

**Setting.** Sample $nN$ individuals at random from a population with unknown prevalence $p \in (0,1)$ and form $n$ pools of size $N$. Let $X_i^{(N)} = 1$ if pool $i$ tests positive and $X_i^{(N)} = 0$ otherwise, let $\bar X_n^{(N)} = \frac1n\sum_{i=1}^n X_i^{(N)}$, let $\hat p = 1 - (1 - \bar X_n^{(N)})^{1/N}$, and let $q_\alpha$ be the standard normal quantile of order $1 - \alpha/2$.

**Detection probability.** Let $c_{\mathrm{cens}}$ be the censoring (positivity) threshold of the RT-qPCR cycle threshold, let $C$ be the viral load of an infected sample, and let $\log_2$ be the base-2 logarithm. Let $\Phi(c^{(N)}_{\mathrm{cens}}) \in (0,1]$ be the probability that a pool of size $N$ containing a single infected sample is detected; under the dilution model with measurement error neglected it is $\mathbb{P}\bigl[-\log_2 C \le c_{\mathrm{cens}} - \log_2 N\bigr]$. It is taken as known. The approximation below is not exact: under the dilution model itself a pool with several infected samples is detected more often, since their loads add.

**Proposition.** Assume, as an approximation, that each infected sample in a pool is missed independently with probability $1 - \Phi(c^{(N)}_{\mathrm{cens}})$, so that a pool is positive with probability $1 - (1 - p\,\Phi(c^{(N)}_{\mathrm{cens}}))^N$. Then $\hat p$ estimates $p\,\Phi(c^{(N)}_{\mathrm{cens}})$, and the corrected interval is

$$
\mathrm{CI}_{1-\alpha}(p) = \left[\frac{\hat p}{\Phi(c^{(N)}_{\mathrm{cens}})} \pm \frac{q_\alpha}{\sqrt n}\,\frac{(1 - \bar X_n^{(N)})^{1/N-1}\sqrt{\bar X_n^{(N)}(1 - \bar X_n^{(N)})}}{N\,\Phi(c^{(N)}_{\mathrm{cens}})}\right].
$$

## Proof sketch

Under the approximation, the $X_i^{(N)}$ are i.i.d. Bernoulli with parameter $1 - (1 - p\,\Phi(c^{(N)}_{\mathrm{cens}}))^N$. So the perfect-test argument (strong law, delta method and Slutsky's lemma for $f^{-1}(x) = 1 - (1-x)^{1/N}$) applies with $p$ replaced by $p\,\Phi(c^{(N)}_{\mathrm{cens}})$, and dividing by $\Phi(c^{(N)}_{\mathrm{cens}})$ gives the corrected interval.

## Sources

- Vincent Brault, Bastien Mallein and Jean-François Rupprecht, "Group testing as a strategy for COVID-19 epidemiological monitoring and community surveillance", *PLOS Computational Biology* 17 (2021), e1008726, <https://doi.org/10.1371/journal.pcbi.1008726>. Preprint version: arXiv:2005.06776 (2020), Section IV, Eq. (confidenceinterval), <https://doi.org/10.48550/arXiv.2005.06776>.

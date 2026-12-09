# Threshold limits of the node score

This page asks how the adjusted log-likelihood-ratio node score, which assigns each network node a score from its aggregated p-value, behaves as its significance threshold is moved to the extremes of the unit interval.

**Setting.** A node has aggregated p-value $x \in (0, 1]$. The aggregated p-values are modelled by a beta-uniform mixture whose signal component is $\mathrm{Beta}(a, 1)$, with density $a x^{a-1}$ and fitted shape parameter $0 < a < 1$. For a significance threshold $\tau \in (0, 1)$, the node score is $S(x) = \log\frac{a x^{a - 1}}{a \tau^{a - 1}} = (a - 1)\big(\log x - \log \tau\big)$, which is positive exactly when $x < \tau$; $\log$ is the natural logarithm.

**Proposition.** Let $x \in (0, 1)$. As $\tau \to 0$, $S(x) \to -\infty$ for each fixed $x$; as $\tau \to 1$ all scores become positive, in the sense that for each fixed $x \in (0, 1)$, $S(x) \to (a - 1)\log x > 0$ as $\tau \to 1$ from below, and $S(x) > 0$ for every $\tau \in (x, 1)$. The endpoint $x = 1$ is excluded from the second limit: there $S(1) = (1 - a)\log\tau < 0$ for every $\tau \in (0, 1)$, so $S(1) \to -\infty$ as $\tau \to 0$ and $S(1) \to 0$ from below as $\tau \to 1$.

## Sources

- M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar, T. Müller, "Identifying functional modules in protein–protein interaction networks: an integrated exact approach", Bioinformatics (2008), Section 3.1.2, after Eq. (3), <https://doi.org/10.1093/bioinformatics/btn161> (PMC2718639).

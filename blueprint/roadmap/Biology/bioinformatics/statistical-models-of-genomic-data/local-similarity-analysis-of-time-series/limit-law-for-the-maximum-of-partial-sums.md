# Limit law for the maximum of partial sums

This page is about the running maximum of the partial sums of i.i.d. variables with mean zero and finite positive variance. It asks how this maximum, scaled by the square root of the number of terms, is distributed when the number of terms is large. Local similarity analysis uses it for the terms of its p-value bound.

**Setting.** Let $Z_1, Z_2, \dots$ be random variables, $\sigma^2$ their variance, $S_k = Z_1 + \cdots + Z_k$ the $k$-th partial sum, and $m$ a positive integer, with $\max_{k\le m} S_k$ the maximum of $S_1,\dots,S_m$. $P(\cdot)$ is probability. Let $G(y) = \sqrt{2/\pi}\int_0^{y} e^{-t^2/2}\,dt$ for $y \ge 0$ be the distribution function of $|Z|$, $Z$ standard normal.

**Theorem.** If $Z_1, Z_2, \dots$ are i.i.d. with mean $0$ and variance $\sigma^2 \in (0,\infty)$ and $S_k = Z_1 + \cdots + Z_k$, then $P(\max_{k\le m} S_k \le \sigma\sqrt{m}\,y) \to G(y)$ uniformly in $y \ge 0$ as $m \to \infty$.

## Expansion

The Erdős–Kac invariance principle for maxima of partial sums of i.i.d. variables gives this limit. The invariance principle has an additive $o(1)$ error, so substituting the limit for a fixed number of terms is a heuristic, not a bound that tends to $0$. The authors recommend at least about 30 time points.

## Sources

- W. E. Durno, N. W. Hanson, K. M. Konwar, S. J. Hallam, "Expanding the boundaries of local similarity analysis", BMC Genomics 14 (Suppl 1) (2013) S3, Theorem 3 (Nevzorov–Petrov) and the specialization that follows it, <https://doi.org/10.1186/1471-2164-14-S1-S3>, PMCID PMC3549818.

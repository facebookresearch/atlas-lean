# Order statistics of uniform p-values are beta

This page concerns how several p-values attached to one gene by independent tests are aggregated into one number by taking an order statistic, and what distribution that order statistic has under the null hypothesis.

**Setting.** A gene has $n$ p-values $X_1, \dots, X_n$ from independent tests (for example differential expression and survival association) that are i.i.d. uniform on $(0,1)$ under the null. For $1 \le i \le n$, $X_{(i)}$ is the $i$-th order statistic, the $i$-th smallest of $X_1, \dots, X_n$. $\mathrm{Beta}(p, q)$ is the beta distribution with shape parameters $p, q > 0$, $\binom{n}{l}$ is the binomial coefficient, and $x \in [0, 1]$.

**Lemma.** If a gene has $n$ p-values $X_1, \dots, X_n$ from independent tests that are i.i.d. uniform on $(0,1)$ under the null, then its $i$-th order statistic satisfies

$$X_{(i)} \sim \mathrm{Beta}(i,\ n - i + 1), \qquad \Pr\big(X_{(i)} \le x\big) = \sum_{l = i}^{n} \binom{n}{l} x^{l}(1 - x)^{n - l},$$

so this cumulative distribution function evaluated at the observed $X_{(i)}$ is a single "p-value of p-values" per gene; with missing values $n$ is replaced by the number observed.

## Expansion

The order-statistic law follows because $X_{(i)} \le x$ iff at least $i$ of the $n$ uniform values fall below $x$.

## Sources

- M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar, T. Müller, "Identifying functional modules in protein–protein interaction networks: an integrated exact approach", Bioinformatics (2008), Section 3.1.1, Eq. (2), <https://doi.org/10.1093/bioinformatics/btn161> (PMC2718639).

# Population count cumulant ignores higher orders

This page is about the spike counts of $N$ neurons in one time bin and their sum, the population spike count. It asks which orders of correlation among the single counts can influence a given cumulant of the population count.

**Setting.** Let $X_1,\dots,X_N$ be the spike counts of $N$ neurons in a time bin of width $h$. Let $Z = \sum_{i=1}^N X_i$ be the population count, with $m$-th cumulant $\kappa_m[Z]$. Let $M=\{m_1,\dots,m_k\}$ be a subset of $\{1,\dots,N\}$ of size $k$. Let $\sigma(M)\in\{0,1\}^N$ be its indicator vector, whose $i$-th component is $1$ if $i\in M$ and $0$ otherwise. The $k$-th order correlation among $(X_{m_1},\dots,X_{m_k})$ is measured by the connected cumulant $\kappa_{\sigma(M)}[X]$ of $X=(X_1,\dots,X_N)$. This is the joint cumulant $\kappa[X_{m_1},\dots,X_{m_k}]$. The vector $X$ has correlations of order $k$ if and only if at least one $k$-th order connected cumulant of $X$ is non-zero.

**Theorem.** $\kappa_m[Z]$ depends on the summed correlations (connected cumulants) among the $X_i$ of all orders $\le m$, and is independent of correlations of orders $> m$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The theorem follows from the multilinearity of cumulants: $\kappa_m[\sum_i X_i] = \sum_{i_1,\dots,i_m}\kappa[X_{i_1},\dots,X_{i_m}]$. This is a sum of joint cumulants of order exactly $m$, and each term only sees the correlation structure of at most $m$ of the variables.

## Sources

- B. Staude, S. Grün, S. Rotter, "Higher-order correlations in non-stationary parallel spike trains: statistical modeling and inference", Frontiers in Computational Neuroscience 4 (2010) 16, Theorem 1, <https://doi.org/10.3389/fncom.2010.00016>, PMCID PMC2906200.

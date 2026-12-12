# The always-active DBMF dynamics on a set of classes

For parameters `P`, a finite set $S$
of classes and $x : \iota \to \mathbb{R}$, the next state has entries
$(1 - \delta) x_d + (1 - x_d) \beta \deg_d \sum_{t \in S} m_t x_t$ for $d \in S$ and
$(1 - \delta) x_d$ for $d \notin S$: the susceptible nodes of the classes in $S$ always activate,
those of the other classes never do, and infected nodes never activate.

## Sources

- introduced here, for the dynamics (4.10) of Hota, Sneh and Gupta (2022), SIAM Journal on Control and Optimization 60, S92–S118, numbering of arXiv:2011.00445v2 (the version read), §4.3.2, which is stated there on the infected proportions $x_d(k)$ of the degrees $d \in D'$ of a set $D' \subseteq D$ alone, $x_d(k + 1) = (1 - \delta) x_d(k) + (1 - x_d(k)) \beta d \sum_{t \in D'} m_t x_t(k)$.

# Global stability of total population with travel

This page concerns the total population of a multi-region SIS model in which individuals travel between regions and arrive after a delay. It asks how the regional total populations behave in the long run.

Consider $n \ge 2$ regions $\Omega = \{1,\dots,n\}$. In region $j$ let $N_j$ be the total population, with recruitment $A_j > 0$ and death rate $d_j > 0$. Individuals (susceptible and infective alike) leave region $k$ for region $j$ at per-capita rate $\alpha_{jk} \ge 0$ and travel for time $\tau_{jk} \ge 0$ without births or deaths. Let $l_j = \sum_k \alpha_{kj}$. The $N$-subsystem is the linear delay system

$$\dot N_j = A_j - (d_j + l_j) N_j + \sum_{k} \alpha_{jk} N_k(t - \tau_{jk}), \qquad j \in \Omega.$$

**Theorem.** The $N$-subsystem has a unique positive equilibrium $N^+$, which is globally asymptotically stable.

## Expansion

The total population satisfies a linear cooperative delay system whose coefficient matrix is a nonsingular M-matrix, and this gives the result.

## Sources

- Y. Nakata, G. Röst, "Global analysis for spread of infectious diseases via transportation networks", *Journal of Mathematical Biology* (2015), Theorem 4.2, <https://doi.org/10.1007/s00285-014-0801-z> (PMC7080142).

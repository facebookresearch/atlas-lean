# Linear form of the log-rank statistic

For populations $x$ and censoring indicators $c$
of $m$ patients sorted by survival time, the log-rank statistic is linear in the indicator $x$:

$$V(x, c) = \sum_{i=1}^m x_i \, a_i(c), \qquad
a_i(c) = c_i - \sum_{j=1}^{i} \frac{c_j}{m - j + 1},$$

because $m_1 - \sum_{i < j} x_i = \sum_{i \ge j} x_i$. The weights $a_i(c)$ (`logRankWeight`)
depend on the censoring vector only.

## Sources

- a rearrangement of Eq. (1) of Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1.

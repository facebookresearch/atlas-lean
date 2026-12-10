# Null standard deviation of the log-rank statistic

For populations $x$ and censoring
indicators $c$ of $m$ patients sorted by survival time, with $m_1 = \sum_j x_j$,

$$\sigma(x, c) = \sqrt{m_1 (m - m_1)} \, f(c),$$

with $f(c)$ the censoring factor `nullStdFactor`, which is $0$ for $m \le 1$ by convention.

## Sources

- Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, the standard deviation $\sigma(x, c)$ in the form $\sigma(x^S) f(c)$.

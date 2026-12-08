# Factorization of the null standard deviation

For populations $x$ and censoring
indicators $c$ of $m$ patients sorted by survival time, with $m_1 = \sum_j x_j$ and
$m_0 = m - m_1$,

$$\sigma(x, c) = \sqrt{\frac{m_0 m_1}{m(m-1)}
  \left(\sum_{j=1}^m c_j - \sum_{j=1}^m \frac{c_j}{m - j + 1}\right)},$$

the source's formula, which it rewrites as $\sigma(x, c) = \sqrt{m_1 (m - m_1)} \, f(c)$.

## Sources

- Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1.

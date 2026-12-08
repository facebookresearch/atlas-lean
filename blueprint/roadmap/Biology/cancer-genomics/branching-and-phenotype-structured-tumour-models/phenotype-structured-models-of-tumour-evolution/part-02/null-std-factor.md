# Censoring factor of the null standard deviation

For censoring indicators $c$ of $m$
patients sorted by survival time,

$$f(c) = \sqrt{\frac{1}{m(m-1)}
  \left(\sum_{j=1}^m c_j - \sum_{j=1}^m \frac{c_j}{m - j + 1}\right)},$$

the square root of `nullVarianceFactor`, which is $0$ for $m \le 1$.

## Sources

- Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1.

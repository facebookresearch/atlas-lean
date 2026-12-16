# Censoring factor of the null variance

For censoring indicators $c$ of $m$ patients
sorted by survival time,

$$f(c)^2 = \frac{1}{m(m-1)} \left(\sum_{j=1}^m c_j - \sum_{j=1}^m \frac{c_j}{m - j + 1}\right).$$

It does not depend on the populations. For $m \le 1$ the factor $m (m - 1)$ is $0$ and the value
is $0$ (division by zero is zero), a convention: the source's formula is undefined there.

## Sources

- Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, the formula for $f(c)$.

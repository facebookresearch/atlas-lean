# Bolthausen–Sznitman minimal clade size: moments

This page answers how fast the moments of the minimal clade size of a uniformly chosen individual in the Bolthausen–Sznitman $n$-coalescent grow when the sample size $n$ tends to infinity.

Let $X_n$ be the [minimal clade size](minimal-clade-size-is-a-uniform-chinese-restaurant-table.md) of a uniformly chosen individual in the Bolthausen–Sznitman $n$-coalescent, $n \ge 2$. This is the size of the block that contains the chosen individual at the first coalescence event in which that individual takes part. $E$ denotes expectation and $\log$ the natural logarithm.

**Theorem (Freund–Siri-Jégousse, moment asymptotics).** For every integer $k \ge 1$,

$$\frac{\log n}{n^k}\, E\big(X_n^k\big) \longrightarrow \frac{1}{k} \qquad (n \to \infty).$$

## Depends on

- [Minimal clade size is a uniform Chinese restaurant table](minimal-clade-size-is-a-uniform-chinese-restaurant-table.md)

## Proof depends on

- [Bolthausen–Sznitman minimal clade size: exact law](bolthausen-sznitman-minimal-clade-size-exact-law.md)

## Expansion

Let $K_m$ be the number of occupied tables of a Chinese restaurant process with $m$ customers. For the moments, $\frac{\log n}{1 + K_n} \to 1$ in $L^1$. With the exact law $P(X_n = j+1) = \frac{1}{j} E\big(\frac{1}{1+K_{n-1-j}}\big)$, this gives $P(X_n = j+1) \approx \frac{1}{j \log(n-j)}$. Summing $j^k \cdot \frac{1}{j\log n}$ over $j \le n$ gives $\frac{n^k}{k \log n}$. So the mean minimal clade size is of order $n/\log n$.

## Sources

- F. Freund and A. Siri-Jégousse, *Minimal clade size in the Bolthausen–Sznitman coalescent*, *Journal of Applied Probability* 51 (2014), 657–668, <https://doi.org/10.1239/jap/1409932665>; preprint arXiv:1301.2908, <https://doi.org/10.48550/arXiv.1301.2908>. Theorem 2.5, Section 2.

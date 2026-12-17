# Prefix sums invert the d-gap transform

Let $\mathrm{gaps}$ and $\mathrm{prefixSums}$ be the [d-gap and prefix-sum transforms](d-gaps-and-prefix-sums.md).

1. For every strictly increasing finite list $L = (d_1, \dots, d_m)$ of positive integers ($m \ge 0$, empty list included, with $1 \le d_1 < d_2 < \dots < d_m$), every entry of $\mathrm{gaps}(L)$ is a positive integer ($\ge 1$) and $\mathrm{prefixSums}(\mathrm{gaps}(L)) = L$.
2. Conversely, for every finite list $G = (g_1, \dots, g_m)$ of positive integers ($m \ge 0$, empty list included, with $g_k \ge 1$ for every $1 \le k \le m$), $\mathrm{prefixSums}(G)$ is a strictly increasing finite list of positive integers and $\mathrm{gaps}(\mathrm{prefixSums}(G)) = G$.

## Depends on

- [d-gap and prefix-sum transforms](d-gaps-and-prefix-sums.md)

## Sources

- J. Zobel and A. Moffat, *Inverted Files for Text Search Engines*, ACM Computing Surveys 38(2), Article 6 (2006), Section 8, p. 22.
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3, Table 5.3, p. 96.

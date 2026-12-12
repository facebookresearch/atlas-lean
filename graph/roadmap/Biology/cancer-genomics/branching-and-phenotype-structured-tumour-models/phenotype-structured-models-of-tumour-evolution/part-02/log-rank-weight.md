# Log-rank weight of a patient

For censoring indicators $c$ of $m$ patients sorted by
survival time, the weight of patient $i$ is

$$a_i(c) = c_i - \sum_{j=1}^{i} \frac{c_j}{m - j + 1},$$

with patients numbered $1, \dots, m$ as in the source; for `i : Fin m` the sum runs over the
patients `j ≤ i` with denominator $m - j$.

## Sources

- built from the censoring indicators $c_j$ and the denominators $m - j + 1$ of Eq. (1) of Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1.

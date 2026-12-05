# Characteristic polynomials of the missegregation generator

The real polynomials
$P_0 = 1$, $P_1 = X + 1$ and
$P_n = (X + n) P_{n-1} - \frac{n(n-1)}{4} P_{n-2}$ for $n \ge 2$.
For every $N$, $P_N = \det(XI - J)$ is the characteristic polynomial of the $N \times N$
generator (`charpoly_generator`), and $P_N$ is monic of degree $N$ (`poly_monic_natDegree`). The
coefficient $\frac{n(n-1)}{4} = J_{n,n-1} J_{n-1,n}$ enters with the minus sign that the
expansion of the tridiagonal determinant along its last row gives.

## Sources

- S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447 (PMC6150543), Results, Lemma 3 (I) for the matrix $J$ of Eq. (2), and Eq. (3), <https://doi.org/10.1371/journal.pcbi.1006447>.

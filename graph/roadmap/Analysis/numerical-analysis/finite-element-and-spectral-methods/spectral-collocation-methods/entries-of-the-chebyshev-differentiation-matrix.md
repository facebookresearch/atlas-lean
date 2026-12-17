# Entries of the Chebyshev differentiation matrix

Let $N \ge 1$, $x_j = \cos(j\pi/N)$ for $j = 0, \dots, N$, $c_0 = c_N = 2$ and $c_i = 1$ for $1 \le i \le N - 1$. The [Chebyshev spectral differentiation matrix](chebyshev-spectral-differentiation-matrix.md) $D_N$ has the entries

$$(D_N)_{00} = \frac{2N^2 + 1}{6}, \qquad (D_N)_{NN} = -\frac{2N^2 + 1}{6}, \qquad (D_N)_{jj} = \frac{-x_j}{2(1 - x_j^2)} \quad (1 \le j \le N - 1),$$

$$(D_N)_{ij} = \frac{c_i}{c_j}\, \frac{(-1)^{i+j}}{x_i - x_j} \qquad (i \ne j).$$

The off-diagonal entries are $\ell_j'(x_i)$ for the Lagrange basis $\ell_j$ of the Chebyshev points, which the barycentric weights $w_j = (-1)^j/c_j$, up to a common factor, give as $\ell_j'(x_i) = \frac{w_j/w_i}{x_i - x_j}$. The diagonal follows because each row sums to zero, $D_N$ being exact on constants.

## Depends on

- [Chebyshev spectral differentiation matrix](chebyshev-spectral-differentiation-matrix.md)

## Proof depends on

- [Barycentric weights for Chebyshev points](../../interpolation-and-quadrature/polynomial-and-spline-interpolation/barycentric-interpolation/barycentric-weights-for-chebyshev-points.md)

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 8.2, the coefficients (8.2.2) and Theorem 8.4 ("Chebyshev spectral differentiation"). <https://people.maths.ox.ac.uk/trefethen/pdetext.html>

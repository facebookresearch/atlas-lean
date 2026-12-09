# Chebyshev spectral differentiation matrix

Let $N \ge 1$ and let $x_j = \cos(j\pi/N)$, $j = 0, \dots, N$, be the Chebyshev (extreme) points. For a vector $v = (v_0, \dots, v_N)$ let $q$ be the unique polynomial of degree at most $N$ with $q(x_j) = v_j$ for all $j$. The *first-order Chebyshev spectral differentiation matrix* $D_N$ is the $(N+1) \times (N+1)$ matrix with

$$(D_N v)_j = q'(x_j), \qquad j = 0, \dots, N,$$

that is, $D_N$ maps the values of a function at the Chebyshev points to the derivatives of their polynomial interpolant at the same points. It is exact on polynomials of degree at most $N$, so $D_N^{N+1} = 0$. Higher-order matrices are defined in the same way with $q^{(m)}$, and boundary conditions are imposed by modifying rows and columns.

For example, $D_1 = \begin{pmatrix} \frac12 & -\frac12 \\ \frac12 & -\frac12 \end{pmatrix}$ and $D_2 = \begin{pmatrix} \frac32 & -2 & \frac12 \\ \frac12 & 0 & -\frac12 \\ -\frac12 & 2 & -\frac32 \end{pmatrix}$.

## Expansion

Statement prerequisites:

- [Chebyshev interpolant](../../approximation-theory/chebyshev-series-and-interpolation/cheb-interp.md)

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 8.2, "Chebyshev differentiation matrices": the definition (8.2.1) by polynomial interpolation, the matrices $D_1$, $D_2$, $D_3$, the remark that they are not normal, and Exercise 8.2.1 (nilpotency). <https://people.maths.ox.ac.uk/trefethen/pdetext.html>

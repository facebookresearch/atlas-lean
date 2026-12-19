# The Gauss methods satisfy B(2s), C(s) and D(s)

For every $s \ge 1$ the tableau $(A, b, c)$ of the [$s$-stage Gauss method](gauss-legendre-runge-kutta-method.md) satisfies the [simplifying conditions](simplifying-conditions.md) $B(2s)$, $C(s)$ and $D(s)$:

$$\sum_{i=1}^{s} b_i\, c_i^{k-1} = \frac1k \quad (k = 1, \dots, 2s), \qquad \sum_{j=1}^{s} a_{ij}\, c_j^{k-1} = \frac{c_i^k}{k} \quad (i, k = 1, \dots, s),$$

$$\sum_{i=1}^{s} b_i\, c_i^{k-1} a_{ij} = \frac{b_j\,(1 - c_j^k)}{k} \quad (j, k = 1, \dots, s).$$

By $B(2s)$, the quadrature rule $\int_0^1 \varphi(x)\, dx \approx \sum_i b_i\, \varphi(c_i)$ integrates every real polynomial of degree at most $2s - 1$ exactly. For $s = 1$ the conditions read $b_1 = 1$, $b_1 c_1 = \tfrac12$, $a_{11} = c_1$ and $b_1 a_{11} = b_1 (1 - c_1)$, which the implicit midpoint rule satisfies.

## Depends on

- [Gauss–Legendre Runge–Kutta method](gauss-legendre-runge-kutta-method.md)
- [Simplifying conditions B(p), C(l) and D(m)](simplifying-conditions.md)

## Proof depends on

- [Gaussian quadrature](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature.md)
- [Gaussian quadrature is exact to degree 2n + 1](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature-is-exact-to-degree-2n-plus-1.md)
- [Interpolatory quadrature rules](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/interpolatory-quadrature.md): by $B(s)$ and the distinct nodes, $b$ is the vector of interpolatory weights, so the rule is the Gaussian quadrature.
- Uniqueness of the solution of a linear system whose matrix is the Vandermonde matrix of distinct nodes.

## Related topics

- [Order 2s of the Gauss methods](order-of-the-gauss-methods.md): the use of these conditions.

## Sources

- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Example 2.8, pp. 30–31: the Gauss–Legendre schemes satisfy $B(2s)$, $C(s)$ and $D(s)$, (2.6), with a reference for the proof, and the case $s = 1$; Remark 2.7, p. 30, for $B(p)$ as exactness of the quadrature rule. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
- K. Strehmel, R. Weiner and H. Podhaisky, *Numerik gewöhnlicher Differentialgleichungen*, 2nd edition, Springer Spektrum, 2012, Section 8.1.2, the proof to which John refers (not read; unverified).

# Order and A-stability of the Gauss–Legendre Runge–Kutta methods

For $s \ge 1$ let $0 < c_1 < \dots < c_s < 1$ be the zeros of the degree-$s$ orthogonal polynomial for the weight $1$ on $[0, 1]$ (the Legendre polynomial transplanted to $[0, 1]$), and let the *$s$-stage Gauss method* be the [Runge–Kutta method](runge-kutta-method.md) with these nodes whose coefficients satisfy

$$\sum_{j=1}^{s} a_{ij}\, c_j^{k-1} = \frac{c_i^k}{k}, \qquad \sum_{j=1}^{s} b_j\, c_j^{k-1} = \frac1k, \qquad i, k = 1, \dots, s,$$

the simplifying conditions $C(s)$ and $B(s)$. Since the nodes are distinct, these Vandermonde systems determine $A$ and $b$ uniquely; equivalently $a_{ij} = \int_0^{c_i} \ell_j$ and $b_j = \int_0^1 \ell_j$ for the Lagrange basis polynomials $\ell_j$ of the nodes, so $b$ is the vector of Gauss–Legendre quadrature weights on $[0, 1]$ and the method is the collocation method at these nodes. For $s = 1$ it is the implicit midpoint rule, and for $s = 2$ it has $c = (\tfrac12 - \tfrac{\sqrt3}{6}, \tfrac12 + \tfrac{\sqrt3}{6})$, $a_{11} = a_{22} = \tfrac14$, $a_{12} = \tfrac14 - \tfrac{\sqrt3}{6}$, $a_{21} = \tfrac14 + \tfrac{\sqrt3}{6}$, $b = (\tfrac12, \tfrac12)$.

This node covers the following theorem. The $s$-stage Gauss method has order $2s$: for every sufficiently smooth vector field $f$ its local error $y_1 - y(t_0 + h)$ is $O(h^{2s+1})$, and $2s$ is the largest order an $s$-stage Runge–Kutta method can have. It is [A-stable](a-stability-and-l-stability-of-a-runge-kutta-method.md).

Two further facts are remarks, derived here and not part of the statement. For $s = 1$ and $s = 2$ the [stability functions](stability-function-of-a-runge-kutta-method.md) computed from the tableaux above are $(1 + z/2)/(1 - z/2)$ and $(1 + z/2 + z^2/12)/(1 - z/2 + z^2/12)$, the $(1, 1)$ and $(2, 2)$ Padé approximants of $e^z$. For every $s$ the stability function $R$ is the $(s, s)$ Padé approximant of $e^z$: by the rational form it is a quotient $P/Q$ of polynomials of degree at most $s$ with $Q(0) = \det I = 1$; order $2s$ applied to $y' = y$ gives $R(z) - e^z = O(z^{2s+1})$; and a rational function with these degree bounds, nonzero denominator at $0$ and this order is unique, since for two of them, $\tilde P/\tilde Q$ and $P/Q$, the polynomial $P\tilde Q - \tilde P Q = Q\tilde Q\,(P/Q - \tilde P/\tilde Q)$ has degree at most $2s$ and vanishes to order $2s + 1$ at $0$, so it is zero. Moreover $|R(iy)| = 1$ at every real $y$ at which $R$ is defined: the Gauss methods preserve quadratic first integrals, and applying one step to the rotation $u' = i\omega u$ on $\mathbb{C} = \mathbb{R}^2$, whose first integral is $|u|^2$, gives $|R(ih\omega)|\,|u_0| = |u_0|$.

## Expansion

A good expansion has separate pages for: the order of a one-step method (local error $O(h^{p+1})$ for smooth $f$); the collocation characterization (the collocation polynomial through the stage values exists and gives exactly the Runge–Kutta method with the coefficients above); the simplifying conditions $B(p)$, $C(l)$, $D(m)$ and the theorem by which they reduce the order conditions; the facts that the Gauss method satisfies $B(2s)$ (from the exactness of Gaussian quadrature to degree $2s - 1$), $C(s)$ and $D(s)$, which give order $2s$; the bound $2s$ for any $s$-stage method; the identification of the stability function with the $(s, s)$ Padé approximant of $e^z$; and the A-stability of the Gauss methods, each following a source that proves it. The Radau IIA methods (order $2s - 1$, L-stable) fit the same scheme.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](runge-kutta-method.md)
- [A-stability and L-stability of a Runge–Kutta method](a-stability-and-l-stability-of-a-runge-kutta-method.md)
- [Orthogonal polynomial for a weight](../../quadrature-interpolation-and-differentiation/numerical-quadrature/orthogonal-polynomial-for-a-weight.md)

## Proof depends on

- [Lagrange interpolant](../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md): for the collocation form of the coefficients.
- [Gaussian quadrature is exact to degree 2n + 1](../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature-is-exact-to-degree-2n-plus-1.md)
- [Zeros of orthogonal polynomials](../../quadrature-interpolation-and-differentiation/numerical-quadrature/zeros-of-orthogonal-polynomials.md)

## Related topics

- [Runge–Kutta methods preserving quadratic invariants](../geometric-numerical-integration/runge-kutta-methods-preserving-quadratic-invariants.md): the property behind the remark $|R(iy)| = 1$.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, p. 39, "Gauss methods" (Gauss quadrature yields $s$-stage implicit methods that are A-stable and have the optimal order $2s$; the $s = 1$ and $s = 2$ cases with the tableau above) and "Radau methods" (order $2s - 1$, L-stability). <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Remark 2.6 (the simplifying conditions $B(p)$, $C(l)$, $D(m)$, (2.2)) and Example 2.8 (Gauss–Legendre schemes: a method with $s$ stages has the maximal possible order $2s$, obtained by showing $B(2s)$, $C(s)$ and $D(s)$, (2.6); the case $s = 1$ is the implicit midpoint rule), pp. 29–31. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>

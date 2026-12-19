# Gauss–Legendre Runge–Kutta method

Let $s \ge 1$, and let $q$ be a nonzero real polynomial of degree $s$ that is [orthogonal](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/orthogonal-polynomial-for-a-weight.md) for the weight $w \equiv 1$ on $[0, 1]$ to every polynomial of degree at most $s - 1$, for instance the Legendre polynomial $P_s$ transplanted to $[0, 1]$ by $t = 2x - 1$. Any two such polynomials are proportional, and by the [zeros of orthogonal polynomials](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/zeros-of-orthogonal-polynomials.md) the zeros of $q$ are $s$ real numbers $0 < c_1 < \dots < c_s < 1$. The *$s$-stage Gauss method* (Gauss–Legendre Runge–Kutta method) is the [Runge–Kutta method](../runge-kutta-method.md) with these nodes whose matrix $A$ and weights $b$ satisfy the [simplifying conditions](simplifying-conditions.md) $C(s)$ and $B(s)$:

$$\sum_{j=1}^{s} a_{ij}\, c_j^{k-1} = \frac{c_i^k}{k}, \qquad \sum_{j=1}^{s} b_j\, c_j^{k-1} = \frac1k, \qquad i, k = 1, \dots, s .$$

For each $i$ these are linear systems with the Vandermonde matrix $(c_j^{k-1})_{k, j}$ of the distinct nodes, so $A$ and $b$ exist and are unique.

For $s = 1$ the method has $c_1 = a_{11} = \tfrac12$ and $b_1 = 1$: it is the implicit midpoint rule. For $s = 2$ it has

$$c = \left(\tfrac12 - \tfrac{\sqrt3}{6},\ \tfrac12 + \tfrac{\sqrt3}{6}\right), \quad a_{11} = a_{22} = \tfrac14, \quad a_{12} = \tfrac14 - \tfrac{\sqrt3}{6}, \quad a_{21} = \tfrac14 + \tfrac{\sqrt3}{6}, \quad b = \left(\tfrac12, \tfrac12\right).$$

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Simplifying conditions B(p), C(l) and D(m)](simplifying-conditions.md)
- [Orthogonal polynomial for a weight](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/orthogonal-polynomial-for-a-weight.md)
- [Zeros of orthogonal polynomials](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/zeros-of-orthogonal-polynomials.md)

## Proof depends on

None.

## Related topics

- [Gaussian quadrature](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature.md): the quadrature rule with the same nodes.

## Sources

- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2: Example 2.5, p. 29 (the nodes are the $s$ distinct roots of the Legendre polynomial $P_s$ after the change of variable $t = \tfrac2h (x - x_k) - 1$), and Example 2.8, pp. 30–31 (the Gauss–Legendre schemes satisfy (2.6), which contains $C(s)$ and $B(s)$; setting $s = 1$ in (2.6) gives the implicit midpoint rule). Fixing $A$ and $b$ by $C(s)$ and $B(s)$ is this definition's convention. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, p. 39, "Gauss methods": Gauss quadrature yields $s$-stage implicit methods; for $s = 1$ the implicit midpoint rule, and the tableau for $s = 2$. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*, lecture notes, Mathematical Institute, University of Oxford, version of 25 February 2022, Section 6, p. 60: the Gauss–Legendre methods of orders two (the implicit midpoint rule) and four, with their tableaux. <https://people.maths.ox.ac.uk/suli/nsde.pdf>

# Gauss–Legendre Runge–Kutta methods

The $s$-stage Gauss method is the implicit Runge–Kutta method whose nodes are the zeros of the degree-$s$ Legendre polynomial transplanted to $[0, 1]$ and whose coefficients satisfy the simplifying conditions $C(s)$ and $B(s)$. Its tableau also satisfies $B(2s)$ and $D(s)$, which gives it order $2s$, the largest order any $s$-stage Runge–Kutta method can have, and it is A-stable. The one-stage Gauss method is the implicit midpoint rule.

- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)
- [Simplifying conditions B(p), C(l) and D(m)](simplifying-conditions.md)
- [Gauss–Legendre Runge–Kutta method](gauss-legendre-runge-kutta-method.md)
- [The Gauss methods satisfy B(2s), C(s) and D(s)](gauss-methods-satisfy-the-simplifying-conditions.md)
- [An s-stage Runge–Kutta method has order at most 2s](runge-kutta-order-at-most-twice-the-stages.md)
- [Order 2s of the Gauss methods](order-of-the-gauss-methods.md)
- [A-stability of the Gauss methods](gauss-methods-are-a-stable.md)

## Related topics

- [Gaussian quadrature](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature.md): the quadrature rule with the same nodes.
- [Runge–Kutta methods preserving quadratic invariants](../../geometric-numerical-integration/runge-kutta-methods-preserving-quadratic-invariants.md) and [symplectic Runge–Kutta methods](../../geometric-numerical-integration/symplectic-runge-kutta-methods.md): two further properties of the Gauss methods.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, p. 39, "Gauss methods". <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Examples 2.5 and 2.8 and Remarks 2.6 and 2.7, pp. 29–31. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
- E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*, lecture notes, Mathematical Institute, University of Oxford, version of 25 February 2022, Section 6, pp. 59–60. <https://people.maths.ox.ac.uk/suli/nsde.pdf>

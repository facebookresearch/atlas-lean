# Order and A-stability of the Gauss methods

Let $s\ge1$. The $s$-stage [Gauss method](gauss-method.md) has [order](order-of-a-runge-kutta-method.md) $2s$, and no $s$-stage Runge–Kutta method has a larger order. The Gauss method is [A-stable](../a-stability-and-l-stability-of-a-runge-kutta-method.md).

## Depends on

- [Gauss method](gauss-method.md)
- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)
- [A-stability and L-stability of a Runge–Kutta method](../a-stability-and-l-stability-of-a-runge-kutta-method.md)

## Proof depends on

- [A collocation method has the order of its quadrature rule](order-of-a-collocation-method.md)
- [Gaussian quadrature is exact to degree 2n + 1](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature-is-exact-to-degree-2n-plus-1.md): the method satisfies $B(2s)$.
- [The order of an s-stage Runge–Kutta method is at most 2s](order-is-at-most-twice-the-number-of-stages.md)
- [Coefficient identity and positive weights of the Gauss methods](coefficient-identity-of-the-gauss-methods.md)
- [Algebraically stable Runge–Kutta methods are A-stable](algebraically-stable-methods-are-a-stable.md)

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, "Gauss methods", p. 39, for all three statements, without proof. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Example 2.8 (Gauss–Legendre schemes), pp. 30–31, for the order. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.7, for the order (not read; unverified).
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*, 2nd edition, Springer, 1996, Section IV.5, for the A-stability (not read; unverified).

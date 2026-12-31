# Gauss methods

A collocation method replaces the solution on one step by a polynomial that satisfies the differential equation at given nodes. It is a Runge–Kutta method, and its order is the order of the quadrature rule on the same nodes. With the nodes of Gaussian quadrature the order reaches $2s$, the largest value for $s$ stages, and the method is A-stable.

The Radau IIA methods, which use the right end of the step as a node, have order $2s-1$ and are L-stable.

- [Gauss method](gauss-method.md)
- [Order and A-stability of the Gauss methods](order-and-a-stability-of-the-gauss-methods.md)
- [Normalized polynomial pair for diagonal exponential contact](normalized-polynomial-pair-for-diagonal-exponential-contact.md)
- [Stability function of the Gauss methods](stability-function-of-the-gauss-methods.md)

## Collocation

- [Collocation method with given nodes](collocation-method.md)
- [The conditions B(s) and C(s) determine a method with distinct nodes](collocation-methods-and-the-simplifying-conditions.md)
- [Polynomial collocation at distinct Runge–Kutta nodes](polynomial-collocation-at-distinct-runge-kutta-nodes.md)
- [Collocation polynomial reconstruction and stage correspondence](collocation-polynomial-reconstruction-and-stage-correspondence.md)
- [Collocation polynomials approximate the solution and its derivatives](collocation-polynomials-approximate-the-solution.md)
- [A collocation method has the order of its quadrature rule](order-of-a-collocation-method.md)

## Order of a Runge–Kutta method

- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)
- [Runge–Kutta stage residual at zero step](runge-kutta-stage-residual-at-zero-step.md)
- [Stage solutions near the initial state](stage-solutions-near-the-initial-state.md)
- [Simplifying conditions B and C](simplifying-conditions-b-and-c.md)
- [A method of order p satisfies B(p)](order-p-implies-b-p.md)
- [The order of an s-stage Runge–Kutta method is at most 2s](order-is-at-most-twice-the-number-of-stages.md)
- [A positive real bound for a holomorphic germ](a-positive-real-bound-for-a-holomorphic-germ.md)
- [The stability function of a method of order p approximates the exponential](stability-function-of-a-method-of-order-p.md)

## Algebraic stability

- [Coefficient identity and positive weights of the Gauss methods](coefficient-identity-of-the-gauss-methods.md)
- [Squared-modulus balance for a Runge–Kutta stage solution](squared-modulus-balance-for-a-runge-kutta-stage-solution.md)
- [Algebraically stable Runge–Kutta methods are A-stable](algebraically-stable-methods-are-a-stable.md)

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, "Gauss methods" and "Radau methods", pp. 39–40. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Example 2.8, pp. 30–31. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>

# Collocation method with given nodes

Let $c_1,\dots,c_s\in[0,1]$ be distinct, $s\ge1$. The *collocation method* with the nodes $c_1,\dots,c_s$ is the $s$-stage [Runge–Kutta method](../runge-kutta-method.md) with these nodes that satisfies the [simplifying conditions](simplifying-conditions-b-and-c.md) $B(s)$ and $C(s)$. There is exactly one such method, and its coefficients are integrals of the Lagrange basis polynomials for the nodes; see [The conditions B(s) and C(s) determine a method with distinct nodes](collocation-methods-and-the-simplifying-conditions.md).

Condition $B(s)$ says that $b_1,\dots,b_s$ are the weights of the [interpolatory quadrature rule](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/interpolatory-quadrature.md) on $[0,1]$ with these nodes. The name comes from the polynomials that satisfy the differential equation at the nodes: they correspond to the solutions of the stage equations of this method, by [Collocation polynomial reconstruction and stage correspondence](collocation-polynomial-reconstruction-and-stage-correspondence.md).

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Simplifying conditions B and C](simplifying-conditions-b-and-c.md)
- [Interpolatory quadrature rules](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/interpolatory-quadrature.md)

## Proof depends on

- [The conditions B(s) and C(s) determine a method with distinct nodes](collocation-methods-and-the-simplifying-conditions.md): there is exactly one such method.

## Expansion

A good expansion starts by comparing this definition with the one in the section on collocation methods of the last source below, with an exact place. It may then split off the statement that condition $B(s)$ determines the weights.

## Sources

The method is defined here by the two conditions. That it is the method given by collocation polynomials is derived on the [page on these polynomials](collocation-polynomial-reconstruction-and-stage-correspondence.md).

- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Remark 2.6 with (2.2), pp. 29–30, for the conditions. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, p. 39, which names collocation with numerical quadrature as a way to construct implicit methods. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.7, on collocation methods (not read; unverified).

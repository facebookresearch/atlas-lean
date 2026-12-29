# The conditions B(s) and C(s) determine a method with distinct nodes

Let $c_1,\dots,c_s\in[0,1]$ be distinct, $s\ge1$, and let $\ell_1,\dots,\ell_s$ be the Lagrange basis polynomials for these nodes: $\ell_j$ has degree $s-1$, $\ell_j(c_j)=1$ and $\ell_j(c_i)=0$ for $i\ne j$. There is exactly one $s$-stage [Runge–Kutta method](../runge-kutta-method.md) with the nodes $c_1,\dots,c_s$ that satisfies the [simplifying conditions](simplifying-conditions-b-and-c.md) $B(s)$ and $C(s)$. Its coefficients are

$$
a_{ij}=\int_0^{c_i}\ell_j(\tau)\,d\tau,\qquad b_j=\int_0^1\ell_j(\tau)\,d\tau\qquad(1\le i,j\le s).
$$

This is the [collocation method](collocation-method.md) with these nodes.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Simplifying conditions B and C](simplifying-conditions-b-and-c.md)
- [Lagrange basis polynomial](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-basis.md)

## Proof depends on

- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md) and [Polynomial equality from agreement at distinct nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/rational-interpolation-at-distinct-nodes-by-subr/polynomial-equality-at-distinct-nodes.md): interpolation at the $s$ nodes reproduces the polynomials of degree at most $s-1$.
- [Vandermonde determinant](../../../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md): the conditions are a linear system for each row of $A$ and for $b$, whose matrix is invertible because the nodes are distinct.

## Expansion

A good expansion checks the statement against a source on collocation methods, with an exact theorem and page. It gives a page to the linear system that the conditions $C(s)$ and $B(s)$ form for each row of $A$ and for $b$, and one to the conditions for the integrals of the Lagrange basis polynomials.

## Sources

The main result is derived here. The following source is credited for the conditions only.

- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Remark 2.6 and Example 2.8, pp. 29–31, for the conditions. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>

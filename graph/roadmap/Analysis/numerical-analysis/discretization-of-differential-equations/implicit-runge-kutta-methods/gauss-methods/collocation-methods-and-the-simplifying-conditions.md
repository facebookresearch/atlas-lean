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

- [A linear functional on polynomials of degree below s is a unique combination of values at s distinct nodes](../../../quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/linear-functionals-as-combinations-of-values-at-nodes.md): the conditions $C(s)$ and $B(s)$ are the linear systems of its item 2 for the functionals $r\mapsto\int_0^{c_i}r(x)\,dx$ and $r\mapsto\int_0^1r(x)\,dx$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the integral of $x^{k-1}$ from $0$ to $c$ is $c^k/k$.

## Expansion

The linear systems and their solution by the Lagrange basis polynomials have a page of their own, listed first above. What is left is to check the statement against a source on collocation methods, with an exact theorem and page.

## Sources

The main result is derived here. The following source is credited for the conditions only.

- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Remark 2.6 and Example 2.8, pp. 29–31, for the conditions. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>

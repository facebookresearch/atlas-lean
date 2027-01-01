# Gauss method

Let $s\ge1$ and let $q$ be a nonzero real polynomial of degree $s$ with $\int_0^1q(x)r(x)\,dx=0$ for every real polynomial $r$ of degree at most $s-1$, that is, a Legendre polynomial transplanted to $[0,1]$. It has $s$ distinct zeros $c_1<\dots<c_s$, all in $(0,1)$. The *$s$-stage Gauss method* is the [collocation method](collocation-method.md) with the nodes $c_1,\dots,c_s$. Its weights $b_1,\dots,b_s$ are those of the Gaussian quadrature rule with $s$ nodes on $[0,1]$.

For $s=1$ this is the implicit midpoint rule, with $c_1=\tfrac12$, $a_{11}=\tfrac12$ and $b_1=1$. For $s=2$ it has

$$
c=\Bigl(\tfrac12-\tfrac{\sqrt3}6,\ \tfrac12+\tfrac{\sqrt3}6\Bigr),\qquad
A=\begin{pmatrix}\tfrac14&\tfrac14-\tfrac{\sqrt3}6\\[2pt]\tfrac14+\tfrac{\sqrt3}6&\tfrac14\end{pmatrix},\qquad
b=\bigl(\tfrac12,\tfrac12\bigr).
$$

## Depends on

- [Collocation method with given nodes](collocation-method.md)
- [Orthogonal polynomial for a weight](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/orthogonal-polynomial-for-a-weight.md), for the weight $1$ on $[0,1]$
- [Zeros of orthogonal polynomials](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/zeros-of-orthogonal-polynomials.md)
- [Gaussian quadrature](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature.md)

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, "Gauss methods", p. 39, with the tableau for $s=2$. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Example 2.5 and Example 2.8 (Gauss–Legendre schemes), pp. 29–31. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>

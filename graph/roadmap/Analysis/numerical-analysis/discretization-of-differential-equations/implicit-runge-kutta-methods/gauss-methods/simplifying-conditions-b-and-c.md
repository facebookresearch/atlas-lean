# Simplifying conditions B and C

Let $(A,b,c)$ be the tableau of an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) and let $p,q\ge0$ be integers. The tableau satisfies the *simplifying condition* $B(p)$ if

$$
\sum_{j=1}^sb_jc_j^{k-1}=\frac1k\qquad(k=1,\dots,p),
$$

and $C(q)$ if

$$
\sum_{j=1}^sa_{ij}c_j^{k-1}=\frac{c_i^k}k\qquad(i=1,\dots,s,\ k=1,\dots,q),
$$

with the convention $0^0=1$. By linearity $B(p)$ says that $\sum_jb_jr(c_j)=\int_0^1r(x)\,dx$ for every real polynomial $r$ of degree at most $p-1$; the nodes $c_j$ may be any real numbers. If $p\ge1$ and all nodes lie in $[0,1]$, this means that the [quadrature rule](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/quadrature-rule.md) on $[0,1]$ with nodes $c_j$ and coefficients $b_j$ is [exact through degree](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/weight-functions-and-exactness/exactness-of-a-quadrature-rule.md) $p-1$ for the weight $1$. Condition $C(1)$ is $c_i=\sum_ja_{ij}$.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Quadrature rule](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/quadrature-rule.md) and [Exactness of a quadrature rule](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/weight-functions-and-exactness/exactness-of-a-quadrature-rule.md), for nodes in $[0,1]$

## Proof depends on

- [Exact Up To iff moments](../../../quadrature-interpolation-and-differentiation/numerical-quadrature/exact-up-to-iff-moments.md): for nodes in $[0,1]$, exactness of the quadrature rule in terms of its moments.

## Sources

- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Remark 2.6 with (2.2), Remark 2.7 and (2.5), pp. 29–30. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>

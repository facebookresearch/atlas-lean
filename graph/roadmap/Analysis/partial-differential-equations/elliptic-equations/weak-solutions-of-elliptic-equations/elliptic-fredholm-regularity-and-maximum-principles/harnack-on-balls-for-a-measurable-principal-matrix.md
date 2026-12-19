# Harnack comparison on balls for a measurable principal matrix

Fix $n\ge2$ and $0<c_0\le C_0$. Let $A(x)$ be a measurable real symmetric matrix on $\mathbb R^n$ with

$$c_0 |\xi|^2\le \xi^{\mathsf T}A(x)\xi\le C_0 |\xi|^2$$

for every $x,\xi\in\mathbb R^n$. Write $B_s=B_s(z)$ for the open ball of radius $s$ about $z$ and put $Lu=\operatorname{tr}(A D^2u)$. There are no first-order or zeroth-order terms.

There is $C>0$, depending only on $n,c_0,C_0$, such that for every $z$, every $R>0$ and every smooth nonnegative solution of $Lu=0$ in $B_{2R}$,

$$\sup_{B_R} u\le C\inf_{B_R}u.$$

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md): set the lower-order coefficients to zero. The opposite overall sign gives the same homogeneous equation.
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): measurability of the coefficient field.
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smooth means $C^\infty$ on the open ball.

## Proof depends on

- [A normalized interior bound for smooth nondivergence solutions](normalized-interior-bound-for-smooth-nondivergence-solutions.md): normalize by a strictly positive denominator on each larger ball, then compare values on the smaller ball.

## Expansion

First obtain the comparison (7.10) with zero right-hand side by dividing by the infimum on the smaller ball plus a positive number. Let that number tend to zero. Join two points through the center and subdivide the path so consecutive points lie strictly inside the comparison balls. Bound the number of steps independently of $R$ and $u$.

## Sources

- Xavier Cabré, [*Nondivergent elliptic equations on manifolds with nonnegative curvature*](https://web.mat.upc.edu/xavier.cabre/docs/curzercopy.pdf), *Communications on Pure and Applied Mathematics* 50 (1997), 623–665, author’s copy, §2, (2.1)–(2.2), p. 4, Theorem 2.1, (2.3), p. 4, and proof, (7.10)–(7.11), pp. 27–28. Use Euclidean space, which has zero sectional curvature, and $Lu=0$.

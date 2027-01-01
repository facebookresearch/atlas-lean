# Summands of a cone over a point or segment

Let $m\in\{1,2\}$ and let $d_1,\ldots,d_m$ be linearly independent vectors in
$\mathbb R^2$. Put $T=\operatorname{conv}\{0,d_1,\ldots,d_m\}$. The base opposite
zero is the point $d_1$ for $m=1$ and the segment $[d_1,d_2]$ for $m=2$.

For $u\in\mathbb R^2$ and nonempty convex sets $Q,R\subseteq\mathbb R^2$,
the Minkowski sum $Q+R$ equals $u+T$ if and only if there are $a,b\in\mathbb R^2$
and $t\in[0,1]$ such that

$$
a+b=u,\qquad Q=a+tT,\qquad R=b+(1-t)T.
$$

Here $Q+R=\{q+r:q\in Q,r\in R\}$ and $tT=\{tx:x\in T\}$. Both summands contain
at least two points exactly when $0<t<1$.

## Depends on

- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)
- [Convex set](../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): the coefficients of a point in the span are unique.
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md): convexity recovers each scaled hull from its vertices.

## Expansion

Translate both summands to contain zero. For a segment base, compare the two ways
of pairing components from different endpoints to force a common scale. Check the
point base without assuming two independent directions.

## Sources

The description uses convex coordinates. For the cone criterion see S. Gao and A. G. B. Lauder, *Decomposition of Polytopes
and Polynomials*, arXiv:math/0012099v1, §3, Theorem 7, p. 8.

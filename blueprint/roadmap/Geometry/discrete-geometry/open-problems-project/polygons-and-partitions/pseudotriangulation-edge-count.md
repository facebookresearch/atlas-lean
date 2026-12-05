# Edge count of a pseudotriangulation

Let $S$ be a set of $n\ge 3$ points in the plane with no three collinear. If a pseudotriangulation of $S$ has $s$ non-pointed vertices and $E$ edges, including the hull edges, then

$$E=2n-3+s.$$

There is a pointed pseudotriangulation of $S$. Consequently, the minimum edge count over pseudotriangulations of this fixed $S$ is $2n-3$, and a pseudotriangulation attains it if and only if it is pointed.

## Depends on

- [Pseudotriangulations and pointedness](pseudotriangulations-and-pointedness.md)

## Proof depends on

- [Euler's formula for connected plane graphs](../../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-for-connected-plane-graphs.md)

## Proof

Write $f_b$ for the number of bounded faces and $P=n-s$ for the number of pointed vertices. The number of sectors around a vertex is its degree, so the total number of sectors is $2E$. Every bounded face contributes three convex sectors. The exterior sector at each hull corner is reflex, so the unbounded face contributes no convex sector. There are no straight sectors, and each pointed vertex contributes exactly one reflex sector. Thus $2E=3f_b+P$. Including the unbounded face in Euler's formula gives $n-E+f_b+1=2$. Substitution yields $E=3n-3-P=2n-3+s$.

For existence, join one hull vertex to every other site. The resulting star is noncrossing by general position. At its center the incident rays lie in the hull angle, which is smaller than $\pi$; at each other vertex there is only one incident ray. Thus the star is pointed in the open-half-plane sense. Add noncrossing edges while preserving pointedness until no more can be added. This stops because only finitely many segments join pairs of $S$. The maximality characterization in Theorem 2.7 of the survey identifies the resulting graph as a pointed pseudotriangulation of $S$. It therefore attains the edge-count lower bound, and the formula excludes equality when $s>0$.

## Sources

- G. Rote, F. Santos and I. Streinu, [*Pseudo-Triangulations — A Survey*](https://arxiv.org/pdf/math/0612672), arXiv:math/0612672v2, Theorem 2.4 (p. 7) for the angle count and Theorem 2.5 (p. 8) for point sets; §2.4, Theorem 2.7 (p. 9), for the characterization by maximal noncrossing pointed graphs.

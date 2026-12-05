# Edge count of a pseudotriangulation

Let $S$ be a set of $n\ge 3$ points in the plane with no three collinear. If a pseudotriangulation of $S$ has $s$ non-pointed vertices and $E$ edges, including the hull edges, then

$$E=2n-3+s.$$

There is a pointed pseudotriangulation of $S$. Consequently, the minimum edge count over pseudotriangulations of this fixed $S$ is $2n-3$, and a pseudotriangulation attains it if and only if it is pointed.

## Depends on

- [Pseudotriangulations and pointedness](pseudotriangulations-and-pointedness.md)

## Proof depends on

- [Euler's formula for connected plane graphs](../../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-for-connected-plane-graphs.md)
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)

## Proof

Write $f_b$ for the number of bounded faces and $P=n-s$ for the number of pointed vertices. The number of sectors around a vertex is its degree, so the total number of sectors is $2E$. Every bounded face contributes three convex sectors. The exterior sector at each hull corner is reflex, so the unbounded face contributes no convex sector. There are no straight sectors, and each pointed vertex contributes exactly one reflex sector. Thus $2E=3f_b+P$. Including the unbounded face in Euler's formula gives $n-E+f_b+1=2$. Substitution yields $E=3n-3-P=2n-3+s$.

For existence, choose a direction in which the sites have distinct projections and insert them in increasing order. Start with the triangle on the first three sites. Suppose the sites inserted so far have a pointed pseudotriangulation of their hull $K$. The next site $q$ is outside $K$. In the new hull $K'=\operatorname{conv}(K\cup\{q\})$, $q$ has two neighbors $a,b$, both vertices of $K$. Each edge of $K'$ not incident to $q$ is an edge of $K$: its supporting line also supports $K$ along the same segment, since no three sites are collinear. Thus $\partial K'$ replaces one boundary chain from $a$ to $b$ on $K$ by the two segments $aq,qb$. These segments meet $K$ only at $a,b$, respectively, so they and the replaced chain bound a simple polygon filling the addition to the hull.

Add just the edges $aq$ and $qb$, leaving the old chain in the subdivision. The new face has convex corners at $a,q,b$, since their angles in that face are contained in the interior angles of $K'$. At each intermediate vertex of the old chain the face lies locally on the exterior side of $K$, so its angle is the old reflex exterior angle. The new face is therefore a pseudotriangle. The vertices $a,q,b$ are pointed because they are on the new hull; all other vertices keep their incident edges and hence their pointedness. This extends the subdivision at every step, proving existence. The formula then shows that the pointed subdivisions attain the lower bound and that no subdivision with $s>0$ attains it.

## Sources

- G. Rote, F. Santos and I. Streinu, [*Pseudo-Triangulations — A Survey*](https://arxiv.org/pdf/math/0612672), arXiv:math/0612672v2, Theorem 2.4 (p. 7) for the angle count and Theorem 2.5 (p. 8) for point sets; §3.1, proof of Theorem 3.1 (p. 14), for the convex-hull insertion step.

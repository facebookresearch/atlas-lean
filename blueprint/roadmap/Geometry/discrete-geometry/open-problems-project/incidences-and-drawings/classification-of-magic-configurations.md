# Classification of magic configurations

Let $P\subseteq\mathbb{R}^2$ be a magic configuration of $n\ge 2$ points. Then at least one of the following holds:

1. $P$ is in general position: no three distinct points of $P$ are collinear.
2. At least $n-1$ points of $P$ lie on one affine line. This includes the case in which all the points are collinear.
3. $n=7$, and $P$ is projectively equivalent over $\mathbb{R}$ to the failed Fano configuration: the four corners of the complete quadrangle and the three intersections of opposite sides in the [seven-point example](weights-for-the-seven-point-magic-configuration.md). Here projective equivalence means that a real projectivity of $\mathbb{RP}^2$ takes the representative onto $P$, with both seven-point sets in the affine chart $[x:y:1]$.

The alternatives classify the underlying point sets, not their weight assignments.

## Depends on

- [Magic configurations of weighted planar points](magic-configurations-of-weighted-planar-points.md)
- [Sets with no three collinear points](../../part-01/convex-and-general-position-of-point-sets/non-trilinear.md)
- [Projectivity and projective linear group](../../../affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md)
- [Weights for the seven-point magic configuration](weights-for-the-seven-point-magic-configuration.md), for the representative point set.

## Proof depends on

- [Ordinary lines of a finite planar point set](../../part-04/growth-of-the-number-of-ordinary-lines/ordinary-lines.md) and the [Sylvester–Gallai theorem](../../part-02/sylvester-gallai.md).
- The Kelly–Moser lower bound of $3m/7$ ordinary lines for $m$ noncollinear points.
- Point–line duality on the sphere (a point becomes a great circle and a line becomes a pair of antipodal points), Euler's formula for the spherical arrangement, and Levi's theorem that each line in a non-pencil real projective line arrangement is incident to at least three triangular faces. Theorems 2–3 and §2 of the cited paper use these in the arrangement classification.

## Expansion

Separate the ordinary-line reduction (the weight of each point on an ordinary line is $1/2$ outside the near-pencil case) from the classification of the resulting two classes of great circles. In the arrangement argument, isolate the Euler charge identity, the exceptional quadrangle criterion of Claim 4, and the local charge transfers and final use of Levi's theorem.

## Sources

- E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, [*There Are Not Too Many Magic Configurations*](https://doi.org/10.1007/s00454-007-9023-0), Discrete Comput. Geom. 39 (2008), 3–16, Theorem 1 and Fig. 1 (p. 4); proof reduction in §1 and arrangement argument in §2.
- [The Open Problems Project, problem 65](https://topp.openproblem.net/p65), Statement and Status/Conjectures.

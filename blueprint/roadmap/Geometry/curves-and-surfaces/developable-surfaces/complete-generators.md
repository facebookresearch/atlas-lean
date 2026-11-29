# Complete parallel lines on a proper flat surface

A cylindrical surface need not be round. Its defining property here is invariance under every translation along one fixed nonzero vector. A connected, properly embedded, smooth noncompact flat surface without boundary has such a direction globally, even at points where the normal has zero differential. No straight axis or parametrisation of the plane is assumed.

## Expansion

- For a unit vector $e$ and a set $M\subset\mathbb R^3$, containing $p+\mathbb R e$ for every $p\in M$ is equivalent to $M=\{q+te:q\in M\cap e^\perp,\ t\in\mathbb R\}$. Each generator meets that perpendicular plane exactly once.
- Suppose $M$ is nonempty, connected, smooth, embedded, noncompact, without boundary, closed as a subset of $\mathbb R^3$, and $K=0$ everywhere. A ruling starting where the shape operator has rank one extends as a whole line of rank-one points. It cannot meet a point of rank zero at finite arclength: the reciprocal nonzero principal curvature is affine along the ruling, so the curvature cannot tend to zero at a finite endpoint. Properness gives completeness for extending the line.
- Under the same hypotheses there exists a single unit vector $e$ such that $p+\mathbb R e\subset M$ for **every** $p\in M$. This includes points on the boundary and in the interior of the rank-zero set; extending one rank-one ruling does not by itself settle these cases. An arbitrary open piece of a flat cone need not contain any complete line.
- For such a direction the section $M\cap e^\perp$ is a properly embedded smooth plane curve without boundary: height along $e$ has derivative one on the tangent vector $e$. Translation gives a diffeomorphism from that section times $\mathbb R$ onto $M$, with inverse given by orthogonal projection and height. The section can be a circle, so the surface need not be diffeomorphic to the plane.

## Depends on

- [Rulings and Gaussian curvature of a regular surface patch](ruled-patches.md)

## Proof depends on

- [Flat surface coordinates and reciprocal curvature on the rank-one locus](principal-rulings.md)
- [The implicit function theorem for taking a transverse section](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7#page=97), v7, §§8A–D, pp. 76–78 (embedded, proper and open surfaces); §10D, the theorem following Exercise 10.12, p. 97. The theorem is stated there with indications, not proved by the local chart calculation alone.
- M. P. do Carmo, *Differential Geometry of Curves and Surfaces*, revised second edition, Dover, 2016, §5-3, Proposition 5, p. 337 (closed embedded surfaces are complete); §5-8, pp. 414–421, especially Propositions 2–3 and the proof of the theorem. The proof controls the limiting rulings at the boundary of the rank-one locus and deals separately with open planar regions; it does not assume a global plane chart.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=213), 12 January 2011, §4.5, Exercise 4.65(ii), p. 205 (cylinder over a plane curve, not the global classification).

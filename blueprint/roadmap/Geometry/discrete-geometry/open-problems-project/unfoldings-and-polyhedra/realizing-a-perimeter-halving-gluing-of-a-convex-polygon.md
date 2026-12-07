# Realizing a perimeter-halving gluing of a convex polygon

Let $C$ be a convex polygon of positive area and fix a pair of half-perimeter endpoints $x,y$ on its boundary. The intrinsic metric of the [perimeter-halving gluing](perimeter-halving-gluing.md) for this pair is isometric either to the boundary of a convex polytope in $\mathbb{R}^3$ with nonempty interior or to a doubly covered convex polygon. The latter consists of two copies glued along their entire boundary and represents a flat fold. If two full-dimensional convex polytopes realize the given metric, they are congruent.

## Depends on

- [Perimeter-halving gluing](perimeter-halving-gluing.md): the fixed pairing and its quotient length metric.
- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the full-dimensional realization and congruence clause.

## Proof depends on

- [Alexandrov's existence theorem](../../../euclidean-geometry/solid-and-spherical/rigidity-of-convex-polyhedra/alexandrov-existence-theorem.md): realizes the intrinsically convex polyhedral sphere, with the flat alternative.
- [Alexandrov's uniqueness theorem](../../../euclidean-geometry/solid-and-spherical/rigidity-of-convex-polyhedra/alexandrov-uniqueness-theorem.md): compares two full-dimensional realizations of the same intrinsic metric.

## Proof idea

Every straight side of $C$ is shorter than half its perimeter: the complementary boundary path between the side's endpoints is strictly longer than the side by the triangle inequality, since a polygon of positive area cannot have that path contained in the side. Thus $x$ and $y$ cannot lie on the same straight side, where the direct boundary arc would be shorter than half the perimeter. The open chord $xy$ lies in the interior (a boundary point in that chord would put both endpoints on a common supporting side). The chord therefore splits $C$ into two convex polygonal disks, one for each boundary arc.

Use the two endpoint parameters and every parameter at which either arc meets an original polygon vertex to subdivide both arcs. On each successive parameter interval the two boundary pieces are straight and of the same length. After cutting along the chord, glue the chord copies by the identity and the matching arc pieces by arclength. This identifies the whole boundaries of the two disks by a homeomorphism, giving a topological sphere. The isometric edge gluings give its polyhedral presentation with the same intrinsic quotient length metric.

Away from the seam the metric is locally Euclidean, including the interior of the rejoined chord. At a seam vertex the total angle is the sum of the angles at its one or two distinct preimages on $\partial C$; at either chord endpoint its two cut angles add back to its original angle. Each preimage contributes an angle in $(0,\pi]$, with angle $\pi$ at a subdivision point on a straight side. Thus the total angle is positive and at most $2\pi$, giving nonnegative curvature that is strictly less than $2\pi$. The existence theorem applies, and the uniqueness theorem applies when comparing two realizations with nonempty interior. This finite polyhedral argument is for polygonal inputs only.

## Expansion

Specify the finite edge identifications and the quotient metric in a polyhedral-surface model, then state the sphere and cone-angle verification before linking the realization to Alexandrov's theorem.

## Sources

- E. D. Demaine, M. L. Demaine, A. Lubiw, and J. O'Rourke, [*Enumerating Foldings and Unfoldings between Polygons and Polytopes*](https://martindemaine.org/papers/Aleks_GC2002/), *Graphs and Combinatorics* **18** (2002), 93–104, §3.1, Lemma 2 (every half-perimeter choice), and §2 (sphere and angle conditions, including the flat case).
- E. D. Demaine and J. O'Rourke, [*A Survey of Folding and Unfolding in Computational Geometry*](https://library.slmath.org/books/Book52/files/12dem.pdf), in *Combinatorial and Computational Geometry*, MSRI Publications **52** (2005), §4.2, pp. 196–198 (gluing criterion and flat realizations).

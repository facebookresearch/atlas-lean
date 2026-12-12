# Thurston's asymptotic fullerene growth theorem

Fullerenes correspond to lattice points of positive area for a Hermitian form of signature $(1,9)$ on $\mathbb C^{10}$, modulo a lattice group, with area proportional to the number of vertices; hence the number of fullerenes with at most $n$ vertices grows like $n^{10}$.

Use fullerenes as in the [Grünbaum–Motzkin existence theorem](grunbaum-motzkin-fullerene-existence-theorem.md); count them up to isomorphism of plane graphs. The dual of a fullerene with $n$ vertices is a triangulation $T$ of the $2$-sphere with $n$ triangles, twelve vertices of degree $5$ and all other vertices of degree $6$. Giving each triangle the metric of a unit equilateral triangle makes $T$ a flat metric on $S^2$ with twelve cone points of cone angle $5\pi/3$ (curvature $\pi/3$). Let $\mathcal M$ be the space of flat metrics on $S^2$ with twelve cone points of cone angle $5\pi/3$, up to orientation-preserving isometry.

**Theorem.**

1. Developing such a metric gives local coordinates in which $\mathcal M$ is an open subset of the projectivization of the positive cone of a Hermitian form of signature $(1,9)$ on $\mathbb C^{10}$, the form being the area; completing by allowing cone points to collide, $\mathcal M$ becomes a complex hyperbolic orbifold $\mathbb{CH}^9/\Gamma$ of finite volume, with $\Gamma$ a lattice in $\mathrm{PU}(1,9)$ defined over the Eisenstein integers $\mathbb Z[e^{2\pi i/3}]$.
2. Triangulations of $S^2$ by equilateral triangles with all vertex degrees in $\{5,6\}$, hence fullerenes up to orientation-preserving isomorphism, correspond to $\Gamma$-orbits of points of positive area in an Eisenstein lattice $\Lambda\subset\mathbb C^{10}$ that lie in $\mathcal M$, that is, off the collision hyperplanes where two or more of the twelve cone points coincide; the area equals a fixed constant times the number of triangles, that is, of fullerene vertices. Positive-area lattice points on the collision hyperplanes correspond instead to equilateral triangulations having a vertex of degree at most $4$, which are not fullerene duals.
3. Consequently there are constants $0<c\le C$ such that, for all $n\ge20$, the number $N(n)$ of isomorphism classes of fullerenes with at most $n$ vertices (counted with or without identifying mirror images, which changes counts by a factor at most $2$) satisfies

$$c\,n^{10}\le N(n)\le C\,n^{10}.$$

The lattice points on the collision hyperplanes with area at most a constant times $n$ number $O(n^9)$, so excluding them does not change this order.

## Context

Research-level geometry and topology applied to chemistry. Counting lattice points in a ball of complex hyperbolic space explains why the number of fullerene isomers $\mathrm C_n$ grows on average on the order of $n^9$ over even vertex counts (there are none with an odd number of vertices), as observed in exhaustive enumerations of carbon cages.

## Depends on

- [Grünbaum–Motzkin existence theorem for fullerenes](grunbaum-motzkin-fullerene-existence-theorem.md)

## Proof depends on

- [Grünbaum–Motzkin existence theorem for fullerenes](grunbaum-motzkin-fullerene-existence-theorem.md)

## Expansion

Cut the sphere along a spanning tree of the cone points and develop into $\mathbb C$; the holonomy lies in rotations by multiples of $\pi/3$, and the positions of the developed cone points modulo translations and the common rotation give $10$ complex parameters on which area is a Hermitian form of signature $(1,9)$ (positivity of curvature at every cone point is what gives the signature). For an equilateral triangulation the developing coordinates lie in $\mathbb Z[e^{2\pi i/3}]$, and conversely every lattice point of positive area in the image yields an equilateral triangulation, which is the dual of a fullerene exactly when the twelve cone points stay distinct, that is, when the point lies off the collision hyperplanes; points on these hyperplanes give vertices of degree at most $4$. Changing the cutting tree acts by a group $\Gamma$ of lattice-preserving isometries, and Deligne–Mostow-type arguments show the completed quotient has finite volume. Counting $\Lambda$-points in the region of area at most $n$ modulo $\Gamma$ is a lattice point count in a ball of a $20$-dimensional real cone, giving the order $n^{10}$; the collision hyperplanes are real-codimension-two sublattice regions whose points of area at most $n$ number $O(n^9)$, so removing them leaves the order $n^{10}$. Missing prerequisites on the graph: flat cone metrics on surfaces, the developing map, complex hyperbolic space, lattices in $\mathrm{PU}(1,9)$, and lattice point counting under a finite-covolume group.

## Sources

- William P. Thurston, *Shapes of polyhedra and triangulations of the sphere*, Geometry and topology monographs (1998), 511–549. <https://doi.org/10.2140/gtm.1998.1.511>

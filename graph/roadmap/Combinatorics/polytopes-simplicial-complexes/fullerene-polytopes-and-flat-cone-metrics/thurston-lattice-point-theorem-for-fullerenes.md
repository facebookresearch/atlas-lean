# Thurston's lattice-point theorem and growth bound for fullerenes

Fullerenes correspond to lattice points of positive square norm in a Hermitian lattice of signature $(1,9)$, modulo a group acting on complex hyperbolic $9$-space with finite-volume quotient, the square norm counting triangles of the dual; hence there are $O(n^{10})$ fullerenes with at most $n$ vertices.

Use fullerenes as in [Fullerene graph](fullerene-graph.md); count them up to isomorphism of plane graphs. The dual of a fullerene with $n$ vertices is a triangulation $T$ of the $2$-sphere with $n$ triangles, twelve vertices of degree $5$ and all other vertices of degree $6$. A triangulation of $S^2$ is *non-negatively curved* if no vertex lies in more than six triangles. Giving each triangle the metric of a unit equilateral triangle makes such a triangulation a flat metric on $S^2$ whose cone points are the vertices of degree less than $6$; for a fullerene dual these are twelve cone points of cone angle $5\pi/3$ (curvature $\pi/3$). Let $\mathcal M$ be the space of flat metrics on $S^2$ with twelve cone points of cone angle $5\pi/3$, up to orientation-preserving similarity (equivalently, normalized to area $1$ and taken up to orientation-preserving isometry), a space of real dimension $18$; and let $\mathbb{CH}^9\subset\mathbb{CP}^9$ be complex hyperbolic $9$-space, the unit ball in $\mathbb C^9$, that is, the positive vectors of a Hermitian form of signature $(1,9)$ on $\mathbb C^{10}$ modulo multiplication by nonzero scalars.

**Theorem.**

1. There are a lattice $L$ in complex Lorentz space $\mathbb C^{1,9}$, defined over the Eisenstein integers $\mathbb Z[e^{2\pi i/3}]$, and a group $\Gamma$ of automorphisms of $L$ such that the non-negatively curved triangulations of $S^2$ correspond to the elements of $L^+/\Gamma$, where $L^+$ is the set of lattice points of positive square norm. The square norm of a lattice point is the number of triangles of its triangulation.
2. The projective action of $\Gamma$ on $\mathbb{CH}^9$ has quotient of finite volume. Developing a flat metric with twelve such cone points gives local coordinates in $\mathbb C^{1,9}$, $10$ complex parameters modulo translation, in which area is a Hermitian form of signature $(1,9)$; so $\mathcal M$, taken up to similarity, is locally modelled on $\mathbb{CH}^9$, and its metric completion, in which cone points may collide, is a complex hyperbolic cone-manifold of finite volume, here an orbifold.
3. Consequently the number of non-negatively curved triangulations of $S^2$ with at most $2n$ triangles is $O(n^{10})$; in particular there are $O(n^{10})$ fullerenes with at most $n$ vertices.

The duals of fullerenes are the triangulations with exactly twelve vertices of degree $5$ and none of degree $4$ or less; they correspond to lattice points in the open stratum $\mathcal M$, where the twelve cone points are distinct.

## Context

Research-level geometry and topology applied to chemistry. Thurston's description of all non-negatively curved triangulations of the sphere as orbits of lattice points explains why the number of fullerene isomers $\mathrm C_n$ grows at most polynomially, with exponent $10$ for the cumulative count. Engel and Smillie later computed the lattice explicitly and gave formulas for the weighted number of such triangulations with a given number of triangles.

## Depends on

- [Fullerene graph](fullerene-graph.md)

## Proof depends on

- [Grünbaum–Motzkin existence theorem for fullerenes](grunbaum-motzkin-fullerene-existence-theorem.md)

## Expansion

Cut the sphere along a spanning tree of the cone points and develop into $\mathbb C$; the holonomy lies in rotations by multiples of $\pi/3$, and the developed edge vectors give $10$ complex parameters modulo translation (Thurston's Proposition 3.2, complex dimension $n-2$ for $n=12$ cone points), on which area is a Hermitian form of signature $(1,9)$, positivity of curvature at every cone point being what gives the signature (Proposition 3.3); quotienting further by $\mathbb C^\times$, that is by scaling and rotation, gives $\mathbb{CH}^9$. For an equilateral triangulation the developing coordinates lie in the Eisenstein integers, and conversely every lattice point of positive square norm yields an equilateral triangulation. Changing the cutting tree acts by the group $\Gamma$, and Thurston's completion theorem (Theorem 3.4), together with the codimension-two criterion of Section 4, shows that the completed quotient is a cone-manifold of finite volume; Theorem 0.2 states this for cone metrics of area $1$ and gives the criterion under which it is an orbifold, which holds here because two equal curvatures $\pi/3$ have $\pi-\pi/3=2\pi/3$ dividing $2\pi$. Counting points of $L^+$ of square norm at most a constant times $n$ modulo $\Gamma$ amounts to the volume of the intersection of a fundamental cone with a ball in a $10$-complex-dimensional indefinite space, which gives the bound $O(n^{10})$ (Section 6). By the Grünbaum–Motzkin face count $f_5=12$, the twelve pentagons put the projective images of the duals' lattice points in the stratum with twelve cone points of curvature $\pi/3$; these images are countably many points of that stratum, not all of it. A good expansion separates the lattice-point correspondence, the finite-volume theorem and the counting bound into pages of their own.

## Sources

- William P. Thurston, *Shapes of polyhedra and triangulations of the sphere*, in *The Epstein Birthday Schrift*, Geometry & Topology Monographs, vol. 1, 1998, pp. 511–549: Theorem 0.1 (p. 512) and Theorem 0.2 in the introduction, Section 3 (*Shapes of polyhedra*) with Proposition 3.2, Proposition 3.3 (p. 527) and Theorem 3.4 (p. 528) and Section 6 (*The icosahedron and other polyhedra*, pp. 535–538). <https://doi.org/10.2140/gtm.1998.1.511>; preprint arXiv:math/9801088, <https://arxiv.org/abs/math/9801088>
- Philip Engel and Peter Smillie, *The number of convex tilings of the sphere by triangles, squares, or hexagons*, Geometry & Topology 22 (2018), no. 5, 2839–2864. <https://doi.org/10.2140/gt.2018.22.2839>

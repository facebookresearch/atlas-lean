# Boundary area term in the box counting law

Fix a rectangular box $B=\prod_{j=1}^{d}(0,a_j)$ with $a_j>0$ and $d\ge2$. Let $|B|$ be its volume, $|\partial B|$ its full boundary area, and $\omega_k$ the volume of the unit ball in $\mathbb R^k$. For the strict counting function of the nonnegative operator $-\Delta$ (counting the Neumann zero when below the threshold), as $\Lambda\to+\infty$ one has

$$N(\Lambda)=\frac{\omega_d|B|}{(2\pi)^d}\Lambda^{d/2}+s\,\frac{\omega_{d-1}|\partial B|}{4(2\pi)^{d-1}}\Lambda^{(d-1)/2}+o\!\left(\Lambda^{(d-1)/2}\right),$$

where $s=-1$ for Dirichlet conditions on all faces and $s=+1$ for Neumann conditions on all faces. The remainder divided by $\Lambda^{(d-1)/2}$ tends to zero.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Eigenvalue counting function](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md)
- [Volume of a domain](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/domain-volume.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Semiclassical counting coefficient](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/semiclassical-counting-coefficient.md)

## Proof depends on

- [Strict box eigenvalue counts by orthants](strict-box-eigenvalue-counts-by-orthants.md)
- [Lattice-point count of a dilate with boundary error](../../../../Geometry/discrete-geometry/part-01/lattice-points-in-dilated-regions/lattice-point-count-asymptotics.md): on each coordinate hyperplane this gives its leading count from volume; the boundary-order error for the full ellipsoid is not the little-o discrepancy needed for its contribution.

## Expansion

Attach the full-ellipsoid little-o lattice discrepancy of Theorem 13.2.3, p. 365, and the coordinate-hyperplane contributions before Theorem 13.2.4, p. 366, which distinguish the signs of the boundary term.

## Related topics

- [Duistermaat–Guillemin refinement of Weyl's law under non-periodicity](../duistermaat-guillemin-two-term-weyl-law.md): a refinement on a manifold without boundary, not a boundary-area contribution for a box.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=376), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.2, Theorems 13.2.2–13.2.3, p. 365; running asymptotic for the two orthant counts and identification with boundary area immediately before Theorem 13.2.4, p. 366; (13.2.7)–(13.2.8) for the two signs and remainder.

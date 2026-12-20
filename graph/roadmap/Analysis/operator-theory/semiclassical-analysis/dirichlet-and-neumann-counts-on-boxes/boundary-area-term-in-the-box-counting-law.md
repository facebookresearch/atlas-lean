# Boundary area term in the box counting law

Fix a rectangular box $B=\prod_{j=1}^{d}(0,a_j)$ with $a_j>0$ and $d\ge2$. Let $|B|$ be its volume, $|\partial B|$ its full boundary area, and $\omega_k$ the volume of the unit ball in $\mathbb R^k$. For the strict counting function of the nonnegative operator $-\Delta$ (counting the Neumann zero when below the threshold), as $\Lambda\to+\infty$ one has

$$N(\Lambda)=\frac{\omega_d|B|}{(2\pi)^d}\Lambda^{d/2}+s\,\frac{\omega_{d-1}|\partial B|}{4(2\pi)^{d-1}}\Lambda^{(d-1)/2}+o\!\left(\Lambda^{(d-1)/2}\right),$$

where $s=-1$ for Dirichlet conditions on all faces and $s=+1$ for Neumann conditions on all faces. The remainder divided by $\Lambda^{(d-1)/2}$ tends to zero.

$N_D$ uses the Dirichlet spectrum of the open box. For $N_N$ the eigenvalues, with multiplicity, are those of the self-adjoint operator of the form $v\mapsto\int_B |\nabla v|^2$ on $H^1(B)$. The count in each case is strict at the threshold.

## Depends on

- [Dirichlet spectrum of an open set](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Eigenvalue counting function](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md)
- [Volume of a domain](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/domain-volume.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Semiclassical counting coefficient](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/semiclassical-counting-coefficient.md)
- [Sobolev space $H^1(U)$](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Proof depends on

- [Strict box eigenvalue counts by orthants](strict-box-eigenvalue-counts-by-orthants.md): let $A$ be the full lattice count and $A_j$ the count in the section $m_j=0$, all with the same strict cutoff. A point with no zero coordinates has $2^d$ sign choices; a point with exactly one zero has $2^{d-1}$. Thus $2^d N_D=A-\sum_j A_j+O(\Lambda^{(d-2)/2})$ and $2^d N_N=A+\sum_j A_j+O(\Lambda^{(d-2)/2})$. The error allows for points with at least two zero coordinates: each remaining coordinate has $O(\sqrt\Lambda)$ possible integer values.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): stretch the open unit ball by the diagonal factors $a_i\sqrt\Lambda/\pi$ to get the full ellipsoid, and omit the $j$th factor for its coordinate section. Their volumes are the appropriate unit-ball volume times the product of the stretch factors.
- [Lattice-point count of a dilate with boundary error](../../../../Geometry/discrete-geometry/part-01/lattice-points-in-dilated-regions/lattice-point-count-asymptotics.md): applied in dimension $d-1$ to a fixed ellipsoidal section at scale $\sqrt\Lambda/\pi$, this gives its volume up to $O(\Lambda^{(d-2)/2})$. In dimension two the sections are intervals with $O(1)$ counting errors. The sum of the face products $\sum_j\prod_{i\ne j}a_i$ is $|\partial B|/2$, giving the stated signs and factor $1/4$.

## Expansion

Attach the little-o discrepancy between the full integer-lattice count in the open dilated ellipsoid and its volume, for arbitrary positive semiaxes in dimension $d\ge2$ (Ivrii, §13.2.2, Theorem 13.2.3, p. 365).

## Related topics

- [Duistermaat–Guillemin refinement of Weyl's law under non-periodicity](../weyl-remainder-for-measure-zero-periodic-directions.md): a refinement on a manifold without boundary, not a boundary-area contribution for a box.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=376), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.2, Theorems 13.2.2–13.2.3, p. 365; running asymptotic for the two orthant counts and identification with boundary area immediately before Theorem 13.2.4, p. 366; (13.2.7)–(13.2.8) for the two signs and remainder.

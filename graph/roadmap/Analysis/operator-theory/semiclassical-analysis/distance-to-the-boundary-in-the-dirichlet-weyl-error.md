# Distance to the boundary in the Dirichlet Weyl remainder

Let $\Omega\subset\mathbb R^d$, $d\ge2$, be a bounded domain with boundary $\Sigma$ of Lebesgue measure zero. Let $N_D(\lambda)$ count the Dirichlet eigenvalues of $-\Delta$ strictly below $\lambda$, with multiplicity. Write $\gamma(x)=\operatorname{dist}(x,\Sigma)$, and let $\Sigma_h=\{x\in\mathbb R^d:\gamma(x)\le h\}$ denote the two-sided boundary layer. Put $a_d=\omega_d/(2\pi)^d$, where $\omega_d$ is the volume of the unit ball.

Using cubes with side length comparable to their distance from the boundary down to scale $\lambda^{-1/2}$ gives the following estimate. For positive constants $c,C$ independent of sufficiently large $\lambda$,

$$\left|N_D(\lambda)-a_d|\Omega|\lambda^{d/2}\right|\le C\lambda^{(d-1)/2}\!\int_{\{x\in\Omega:\gamma(x)\ge c\lambda^{-1/2}\}}\frac{dx}{\gamma(x)}+C\lambda^{d/2}|\Sigma_{c\lambda^{-1/2}}|.$$

Only the first term integrates over the interior away from the boundary. The second pays for cubes at the smallest scale that meet the boundary.

## Depends on

- [Eigenvalue counting function](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md): the count uses a strict spectral threshold.
- [Dirichlet spectrum of an open set](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md): this is the variational Dirichlet realization.
- [Sobolev space $H^1_0(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md): on this possibly irregular domain the form domain is the closure of compactly supported smooth functions in $H^1(\Omega)$; no boundary trace operator is assumed.
- [Semiclassical counting coefficient](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/semiclassical-counting-coefficient.md): the leading coefficient includes the volume of the domain.
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): $\Sigma=\partial\Omega$; its layer is taken in the ambient Euclidean space.

## Proof depends on


- [Variational Eigenvalue antitone](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/variational-laplace-eigenvalues-on-riemannian-ma/variational-eigenvalue-antitone.md): restricting the trial space raises the levels and lowers the strict count; allowing independent Neumann trials on the covering cubes gives the opposite comparison.
- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md): throughout an interior cube the distance differs from the cube’s distance to the boundary by at most the cube diameter.
- [Lattice-point count of a dilate with boundary error](../../../Geometry/discrete-geometry/part-01/lattice-points-in-dilated-regions/lattice-point-count-asymptotics.md): after identifying the cube spectrum with the appropriate orthant of a ball, this gives the required volume term and order of the counting error.
- [Strict orthant counts for the Laplacian on a box](strict-box-orthant-count.md)
- [One-term Weyl counting error on a cube](cube-weyl-counting-error.md)
- [Inner-cube Dirichlet lower bracket](inner-cube-dirichlet-bracket.md)
- [Covering-cube Neumann upper bracket](covering-cube-neumann-bracket.md)

## Expansion

Justify the truncated distance-adapted cubical partition asserted in Remark 13.2.5(a), (13.2.12), p. 369. At cutoff scale $h$ comparable to $\lambda^{-1/2}$, establish a finite cubical cover with disjoint interiors, inner cube sides comparable to their distance from $\partial\Omega$, and boundary cubes of side comparable to $h$. Control the parts omitted by the inner cubes and the excess of the cover by a two-sided boundary layer of thickness a fixed multiple of $h$. With the strict orthant counts, cube remainder, and both spectral brackets in place, justify summing the cube errors: away from that layer use the interior reciprocal-distance integral, and within the layer use the term proportional to $\lambda^{d/2}$ times its volume.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=379), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.4, Remark 13.2.5(a), p. 369, (13.2.12). The cubical upper and lower comparisons with the domain volume and the convention for the two-sided layer are in §13.2.3, pp. 367–368, (13.2.9)–(13.2.10); the orthant count is Theorem 13.2.2, p. 365, and the box estimate is Theorem 13.2.4, (13.2.7), p. 366, with normalization from the calculation immediately above it. Constants absorb fixed multiples in the layer thickness.

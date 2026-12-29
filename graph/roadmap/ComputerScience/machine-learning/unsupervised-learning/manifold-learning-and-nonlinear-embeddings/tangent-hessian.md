# Hessian in tangent coordinates

Let $M\subset\mathbb R^n$ be a smooth $d$-dimensional embedded submanifold without boundary. At a point $m\in M$, choose an orthonormal basis $e_1,\ldots,e_d$ of the tangent space $T_mM$ with its induced inner product.
Use the orthogonal projection onto $m+T_mM$ as a local chart, taking $m$ as origin. Thus a nearby $p\in M$ has coordinates

$$
x_m(p)=(\langle p-m,e_i\rangle)_{i=1}^d.
$$

Write $\tau_m$ for the local inverse with $\tau_m(0)=m$. For $f:M\to\mathbb R$ of class $C^2$ near $m$, the **tangent Hessian** is the Hessian matrix at zero of $f\circ\tau_m$:

$$
(H_f^{\mathrm{tan}}(m))_{ij}=\partial_i\partial_j(f\circ\tau_m)(0),\qquad 1\le i,j\le d.
$$

## Depends on

- [Manifold of smoothness class n](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Tangent space at a point](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)
- [The affine orthogonal projection map](../../../../Geometry/euclidean-geometry/distances-and-projections/orthogonal-projections-onto-affine-subspaces/the-affine-orthogonal-projection-map.md)
- [Map of class C^n between charted spaces](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)

## Proof depends on

- [Inverse function theorem on manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md) for the smooth local inverse $\tau_m$ of $x_m$: the differential at $m$ is the orthonormal coordinate isomorphism $T_mM\to\mathbb R^d$.

## Sources

- D. L. Donoho and C. Grimes, *Hessian eigenmaps: Locally linear embedding techniques for high-dimensional data*, PNAS 100(10) (2003), 5591–5596, [§4, construction of tangent coordinates and first display](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec5).

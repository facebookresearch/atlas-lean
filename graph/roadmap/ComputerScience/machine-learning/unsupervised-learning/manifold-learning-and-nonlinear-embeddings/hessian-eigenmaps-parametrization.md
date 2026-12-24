# Locally isometric parametrizations for Hessian eigenmaps

Let $d<n$ be dimensions and let $\Theta\subseteq\mathbb R^d$ be nonempty, open and connected.
Let $\psi:\Theta\to\mathbb R^n$ be a smooth embedding. Give $M=\psi(\Theta)$ the Riemannian metric induced by the ambient inner product and write $d_M$ for the infimum of path lengths in $M$.

The parametrization is **locally isometric** if each $\theta\in\Theta$ has a neighbourhood $U$ in $\Theta$ such that

$$
d_M(\psi(\theta),\psi(\eta))=\|\theta-\eta\|_2\quad(\eta\in U).
$$

Its isometric coordinates are the functions $\phi_i(m)=(\psi^{-1}(m))_i$ for $1\le i\le d$. The parameter domain need not be convex.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Smooth embeddings](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-embeddings/smooth-embedding.md)
- [Riemannian manifold (distance equal to path length)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-manifold.md)
- [Riemannian extended distance](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)

## Proof depends on

None.

## Sources

- D. L. Donoho and C. Grimes, *Hessian eigenmaps: Locally linear embedding techniques for high-dimensional data*, PNAS 100(10) (2003), 5591–5596, [§2, §3 (LocISO1 and LocISO2), §4 (Theorem) and the opening of the Appendix](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec2).

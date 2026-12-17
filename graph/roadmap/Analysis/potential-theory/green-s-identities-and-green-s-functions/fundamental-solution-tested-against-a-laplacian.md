# Testing the free-space fundamental solution against a Laplacian

Let $u:\mathbb R^n\to\mathbb R$ be twice continuously differentiable and zero outside a compact set. For the free-space kernel $\Phi$ of $-\Delta$ centered at the origin,

$$
\int_{\mathbb R^n}\Phi(y)\,(-\Delta u(y))\,dy=u(0).
$$

## Depends on

- [Free-space fundamental solution of the negative Laplacian](free-space-fundamental-solution.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Green's representation formula with the free-space kernel](representation-by-the-free-space-kernel.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)

## Expansion

- Prove that the support of $u$, being compact, is bounded, so that it lies in an open ball $B(0,R)$ ([Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)).
- Prove that $u(0)=\int_{\partial B(0,R)}\bigl(\Phi\,\partial_\nu u-u\,\partial_\nu\Phi\bigr)\,dS-\int_{B(0,R)}\Phi(y)\,\Delta u(y)\,dy$ ([Green's representation formula with the free-space kernel](representation-by-the-free-space-kernel.md)).
- Prove that if the support of $u$ lies in the open ball $B(0,R)$, then $u$ and its first partial derivatives vanish on $\partial B(0,R)$ (not covered in Driver, 2003, Chapter 43, proof of Corollary 43.7, p. 902).

## Related topics

- [Fundamental solution of the Laplacian in dimension three](../fundamental-solutions-of-the-laplacian/exists-fundamental-solution-laplacian.md) — a distributional formulation in three dimensions.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego, June 9, 2003, Chapter 43, Corollary 43.7, equation (43.13), p. 902.

# Boundary trace estimate with arbitrarily small gradient term

Let $\Omega\subset\mathbb R^d$ be a bounded domain with smooth boundary $\Sigma$. Write $Tv$ for the boundary trace of $v\in H^1(\Omega)$; volume norms use Lebesgue measure on $\Omega$ and boundary norms use surface measure on $\Sigma$. For every $\varepsilon>0$ there is $C_\varepsilon$ independent of $v$ such that

$$\|Tv\|_{L^2(\Sigma)}\le\varepsilon\|\nabla v\|_{L^2(\Omega)}+C_\varepsilon\|v\|_{L^2(\Omega)}.$$

Only the gradient coefficient is prescribed to be small. The coefficient on the volume norm may depend on the domain and on $\varepsilon$.

## Depends on

- [Has Smooth Boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev trace theorem on bounded C¹ domains](../../sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Smooth partitions of unity subordinate to a finite open cover](../../../distributions/test-function-partition-of-unity.md): cover the compact boundary by patches where a fixed unit vector has positive scalar product with the outward normal, bounded below by one half. Combining these vectors with a smooth subordinate partition gives a bounded smooth field Z with bounded divergence and outward normal component at least one half on the boundary.
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): by the Gauss divergence theorem applied to $|v|^2Z$ for smooth $v$, the boundary flux dominates half the squared trace norm. The volume terms involve $(\operatorname{div} Z)|v|^2$ and $Z\cdot\nabla |v|^2$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bound the mixed integral by a constant times $\|v\|_2\|\nabla v\|_2$. Young’s scalar inequality absorbs any prescribed $\varepsilon^2\|\nabla v\|_2^2$ before taking square roots.
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): approximate in the volume Sobolev norm by functions smooth up to the boundary. Boundedness of the ordinary trace passes the inequality to the limit.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=370), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, Theorem 13.1.3(i), (iii), (13.1.6), p. 360. Ivrii states the estimate without proof here; the following inputs verify it independently.

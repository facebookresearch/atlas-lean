# One sign and simplicity at the lowest mixed eigenvalue

Let $\Omega$ be a connected bounded smooth domain. Consider the scalar Laplacian $-\Delta$ with zero Dirichlet trace on a fixed boundary portion and homogeneous Robin data $\partial_\nu u-\alpha u=0$ on the remainder, where $\nu$ is the inward unit normal and $\alpha$ is a real constant. Use the variational realization on $H^1(\Omega)$ with the prescribed zero trace. Every real eigenfunction for the lowest eigenvalue $\lambda_1$ is either nonnegative throughout $\Omega$ or nonpositive throughout $\Omega$. Moreover, the eigenspace for $\lambda_1$ is one-dimensional.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](../robin-penalties-and-the-dirichlet-limit/energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Sobolev trace theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)
- [Domain with `Cᵏ` boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): negate the outward normal derivative for the inward convention.
- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Proof depends on

- [Analytic elliptic regularity](../../analytic-elliptic-regularity.md): the positive and negative parts are eigenfunctions once they are written as linear combinations of $u$ and $|u|$. A part vanishing on a nonempty open subset then vanishes identically by interior analyticity on the connected domain.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): two nonzero one-sign eigenfunctions cannot be orthogonal: after choosing their signs their product is positive on a nonempty open set, since neither vanishes on any such set.

## Expansion

Attach the equality of the ground-state Rayleigh energies for $u$ and $|u|$ and the characterization of a minimizing field as an eigenfunction used in Theorem 13.3.1, p. 371.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=381), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, (13.1.1)–(13.1.5), p. 359; §13.1.2, Theorem 13.1.4(ii), pp. 360–361; §13.3.1, Theorem 13.3.1(a)–(b) and its proof, p. 371.
- Pinned Mathlib: [AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Uniqueness.lean#L205-L208 "AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero") supplies the identity principle after interior analyticity is known, not the eigenfunction theorem.

# Magnetic Reynolds number bounds from speed and strain

Let $V=\{x\in\mathbb R^3:|x|<a\}$ with $a>0$. Fix a magnetic diffusivity $\eta>0$. Prescribe a smooth velocity $u:\overline V\times[0,\infty)\to\mathbb R^3$ with $\nabla\cdot u=0$ in $V$ and $u\cdot n=0$ on its boundary, where $n=x/a$ there. Tangential motion is allowed.

Let $B:\mathbb R^3\times[0,\infty)\to\mathbb R^3$ be continuous. On $V\times(0,\infty)$ assume spatial smoothness, with $\partial_t B$ and all spatial derivatives of order at most two jointly continuous. In this region impose

$$
\partial_t B=\nabla\times(u\times B)+\eta\Delta B,
\qquad \nabla\cdot B=0 \quad\text{in }V,
$$

where $\Delta$ acts component by component. For each time, require $B$ to be spatially $C^1$ on $|x|>a$ with $\nabla\times B=0$ and $\nabla\cdot B=0$ there, and $|B(x,t)|=O(|x|^{-3})$ at infinity.

Use the symmetric strain tensor $S_{ij}=(\partial_i u_j+\partial_j u_i)/2$ for $1\le i,j\le3$. Let $\lambda_{\max}$ denote the largest eigenvalue. With both suprema over $V\times[0,\infty)$, set

$$
\begin{aligned}
U&=\sup |u|, & R_m&=aU/\eta,\\
e&=\sup\lambda_{\max}(S), & R_{m,\mathrm{strain}}&=a^2e/\eta.
\end{aligned}
$$

Allow $+\infty$ for either supremum. Count magnetic energy on both sides of the interface, with unit permeability:

$$
E(t)=\frac12\int_{\mathbb R^3}|B(x,t)|^2\,dx.
$$

**Claim (derived here).** For every $t\ge0$ the following estimates hold independently:

- If $R_m\le\pi$, then

    $$
    E(t)\le E(0)\exp\!\left[-\frac{2\pi\eta}{a^2}(\pi-R_m)t\right].
    $$

- For every finite $e$, without a speed restriction,

    $$
    E(t)\le E(0)\exp\!\left[-\frac{2\eta}{a^2}(\pi^2-R_{m,\mathrm{strain}})t\right].
    $$

The second estimate imposes no constraint if $e=+\infty$. We use nondecay as the criterion for dynamo action. Existence of even one solution with $E(t)\not\to0$ as $t\to\infty$ requires

$$
R_m\ge\pi\qquad\text{and}\qquad R_{m,\mathrm{strain}}\ge\pi^2.
$$

## Depends on

- [Spatial curl](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Spatial divergence](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)
- [Componentwise time derivative](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/time-derivative-component.md)
- [Euclidean Laplacian](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Cross product](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)
- [Eigenvalues](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Nonnegative integrals](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Free-decay Poincaré inequality for a conducting ball](magnetic-free-decay-poincare.md)
- [Divergence theorem](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md)
- [Green's second identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md)
- [Free-space kernel](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)
- [Interior estimates for harmonic derivatives](../../../Analysis/potential-theory/regularity-of-harmonic-functions/interior-derivative-estimates-for-harmonic-functions.md)
- [Smoothness of harmonic functions](../../../Analysis/potential-theory/regularity-of-harmonic-functions/harmonic-functions-are-smooth.md)
- [Rotation averaging with Haar measure](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md)
- [Smooth averaging kernels](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Differentiation under an integrable derivative bound](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Radial and angular Laplacians](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/euclidean-laplacian-in-curvilinear-coordinates/radial-and-unit-sphere-parts-of-the-euclidean-laplacian.md)
- [Norm of a cross product](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/norm-cross.md)
- [Eigenvectors of real symmetric operators](../../../Analysis/inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/apply-eigenvector-basis-real.md), using the orthonormal basis in Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`, lines 292–305.
- [Cyclic triple product](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-cross-permutation.md)
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

Isolate the energy balance including the vacuum and the two estimates for induction. For the strain estimate, account for surface motion rather than imposing zero velocity. Keep the endpoint cases when integrating the differential inequalities.

## Sources

- S. M. Tobias, [*The turbulent dynamo*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/the-turbulent-dynamo/8E03224E306A1DF360489DBA3DB09E06), J. Fluid Mech. 912 (2021), P1, §§2.1.1–2.1.2, (2.2)–(2.7), §2.2 at (2.11) and the following paragraph, §2.3 at (2.13)–(2.14), and §2.4.4, (2.29)–(2.31). We use Tobias's conventions for induction, vacuum matching and strain. For energy we take only the density from (2.11), setting the permeability to one. Here we integrate over all space, including the insulator; (2.13) omits surface terms. We use the largest signed eigenvalue in the strain supremum. The time estimates and their implication for nondecay are derived here.

Tobias (§2.4.4) credits Backus with the strain criterion (2.30) and Childress with the speed criterion (2.31).

Historical references:

- G. Backus, *A class of self-sustaining dissipative spherical dynamos*, Ann. Phys. 4 (1958), 372–447, doi:10.1016/0003-4916(58)90054-x, as credited in Moffatt and Dormy (2019), Ch. 6, §6.2, pp. 146–148 (not read; unverified).
- M. R. E. Proctor, *On Backus' necessary condition for dynamo action in a conducting sphere*, Geophys. Astrophys. Fluid Dyn. 9 (1977), 89–93, doi:10.1080/03091927708242317, as credited in Moffatt and Dormy (2019), Ch. 6, §6.2, pp. 146–148 (not read; unverified).
- H. K. Moffatt and E. Dormy, *Self-Exciting Fluid Dynamos*, 1st ed., Cambridge University Press (2019), doi:10.1017/9781107588691, Ch. 6, §6.2, pp. 146–148 (not read; unverified).

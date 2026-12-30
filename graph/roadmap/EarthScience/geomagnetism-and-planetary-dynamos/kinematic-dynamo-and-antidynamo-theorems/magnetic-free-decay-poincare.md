# Free-decay Poincaré inequality for a conducting ball

Let $a>0$ and $V=\{x\in\mathbb R^3:|x|<a\}$. Take a continuous magnetic field $B:\mathbb R^3\to\mathbb R^3$ satisfying these conditions:

- Inside $V$, the field is smooth and $\nabla\cdot B=0$.
- In the insulating region $|x|>a$, the field is $C^1$ with $\nabla\times B=0$ and $\nabla\cdot B=0$.
- At infinity $|B(x)|=O(|x|^{-3})$.

Continuity matches all three components across the surface. The two sides need not have matching derivatives.

**Claim (derived here).** With Euclidean norms and volume measure,

$$
\int_V |\nabla\times B|^2\,dx
\;\ge\; \frac{\pi^2}{a^2}\int_{\mathbb R^3}|B|^2\,dx.
$$

The field integral includes the exterior. The inequality allows an infinite curl integral, and the zero field gives equality.

## Depends on

- [Curl in three dimensions](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Spatial divergence](../../../Physics/fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)
- [Nonnegative integrals](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Divergence theorem](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md)
- [Smooth averaging kernels](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md)
- [Differentiating a regularised distribution](../../../Analysis/distributions/convolution-regularization/smoothness-and-derivatives-of-a-test-function-regularization.md)
- [Newtonian potential for a smooth compact source](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/newtonian-potentials-of-volume-sources/poisson-equation-for-a-compactly-supported-volume-source.md)
- [Liouville's theorem for harmonic functions](../../../Analysis/potential-theory/regularity-of-harmonic-functions/liouville-theorem-for-bounded-harmonic-functions.md)
- [Green's first identity](../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Radial and angular Laplacians](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/euclidean-laplacian-in-curvilinear-coordinates/radial-and-unit-sphere-parts-of-the-euclidean-laplacian.md)
- [Spherical harmonics: completeness and eigenvalues](../../../Analysis/harmonic-analysis/spherical-harmonics/README.md)
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

Separate the vector potential estimate from the scalar estimates for the spherical average and its mean-zero remainder. Include the energy outside the ball and allow mere continuity across the interface.

## Sources

- S. M. Tobias, [*The turbulent dynamo*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/the-turbulent-dynamo/8E03224E306A1DF360489DBA3DB09E06), J. Fluid Mech. 912 (2021), P1, §§2.1.1–2.1.2, (2.3)–(2.4) and the discussion after (2.7), §2.2 after (2.11) and §2.4.4 before (2.30). These specify the solenoidal field, matching to an insulator, far-field decay and spherical geometry. The integral inequality is derived here.

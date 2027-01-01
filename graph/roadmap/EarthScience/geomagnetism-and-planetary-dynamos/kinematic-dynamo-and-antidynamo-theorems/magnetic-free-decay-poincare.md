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

- [The free-decay inequality for a smooth field and its vector potential](free-decay-inequality-for-a-smooth-field.md), for the regularized field on a slightly larger ball
- [Smooth averaging kernels](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md), for the regularization
- [Differentiating a regularised distribution](../../../Analysis/distributions/convolution-regularization/smoothness-and-derivatives-of-a-test-function-regularization.md)
- [Divergence theorem](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md), inside and outside the ball, for the curl and the divergence of the field across the surface
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) and [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for the bound of the $L^2$ norm of an average
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

The steps have pages of their own: the estimate for the vector potential of a [smooth field](free-decay-inequality-for-a-smooth-field.md), and the [scalar inequality](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-in-a-ball-with-zero-means-on-outer-spheres.md) for its components, which treats the spherical means and the mean-zero remainder. The passage from smooth fields to fields that are only continuous across the surface is the regularization named above. It remains to compare the inequality with a published bound for the free decay of a field in a conducting sphere.

## Sources

- S. M. Tobias, [*The turbulent dynamo*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/the-turbulent-dynamo/8E03224E306A1DF360489DBA3DB09E06), J. Fluid Mech. 912 (2021), P1, §§2.1.1–2.1.2, (2.3)–(2.4) and the discussion after (2.7), §2.2 after (2.11) and §2.4.4 before (2.30). These specify the solenoidal field, matching to an insulator, far-field decay and spherical geometry. The integral inequality is derived here.

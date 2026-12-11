# Area of the image of an open subset of the unit disc

Let $D=\{z\in\mathbb C:|z|<1\}$ and let $g:D\to\mathbb C$ be injective and complex differentiable at every point. For every open set $V\subseteq D$, its image has planar area

$$
\operatorname{area}(g(V))=\iint_V |g'(x+iy)|^2\,dx\,dy.
$$

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): openness in the complex plane.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md): only injectivity on the indicated domain is required.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take $\mathbb C$ as the scalar field.
- [Planar area](../../../../Geometry/discrete-geometry/packings-and-coverings/lebesgue-s-universal-covering-problem/planar-area.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): integration of a nonnegative function against planar area.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the complex norm is the modulus.

## Proof depends on

- [An injective holomorphic map is biholomorphic onto its image](../injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): the restriction to the open set and its inverse are differentiable, as required for the planar change of variables.
- [The Jacobian matrix computes the derivative](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-mul-vec-eq-fderiv.md): the derivative of the map in real coordinates.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): the change-of-variables step on sets with finite integral.

## Expansion

Attach the complex Jacobian calculation on p. 36 of Lebl and the nonnegative image-measure formula in item (38) of Kinnunen; the finite-integral change of variables is only the corresponding integrable case.

## Sources

- Juha Kinnunen, [*Partial Differential Equations*](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=199), 2025 notes, ch. 7, item (38), printed p. 196: the image-measure formula for a measurable subset under a $C^1$ diffeomorphism, specialized here to an open subset of a disc.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=36), version 1.10 (November 5, 2026), §2.2, Jacobian calculation immediately before Theorem 2.2.8, p. 36; §5.6, Theorem 5.6.3, p. 147, on the nonzero derivative and holomorphic inverse.

## Related topics

- [Conformal Derivative Square Integral holds](../../../not-yet-classified/brennan-integrability/conformal-derivative-square-integral-hol.md): a related assertion for maps onto the unit disc, whose image area is fixed.

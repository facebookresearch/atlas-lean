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

Attach the Cauchy–Riemann identification of the real Jacobian determinant with the squared derivative modulus and the nonnegative change-of-variables formula used in Lemma 5.3.7 (p. 23) and equation (1) (p. 25).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 5, §5.3, equation (1) and the sentence identifying its value after Theorem 5.3.9, p. 25; Lemma 5.3.7, p. 23, for the Jacobian calculation. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003090304id_/https://faculty.math.illinois.edu/~r-ash/CV/CV5.pdf).
- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), revised June 18, 2014, §1.11, Theorem 1.44, printed p. 17: the Lebesgue change-of-variables formula for a nonnegative integrand, here the constant one.

## Related topics

- [Conformal Derivative Square Integral holds](../../../not-yet-classified/brennan-integrability/conformal-derivative-square-integral-hol.md): a related assertion for maps onto the unit disc, whose image area is fixed.

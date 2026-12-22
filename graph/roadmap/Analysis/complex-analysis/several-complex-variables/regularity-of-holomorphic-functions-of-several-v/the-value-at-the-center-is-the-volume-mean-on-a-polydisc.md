# The value at the center is the volume mean on a polydisc

Let $a=(a_1,\ldots,a_n)\in\mathbb C^n$, $n\ge1$, and choose radii $r_j>0$. Write $\Delta=\prod_{j=1}^n\{z_j:|z_j-a_j|<r_j\}$. If $f$ is complex-valued and holomorphic on an open neighborhood of $\overline\Delta$, then

$$f(a)=\frac{1}{V(\Delta)}\int_\Delta f(z)\,dV(z),\qquad V(\Delta)=\prod_{j=1}^n\pi r_j^2.$$

Here $dV$ is ordinary $2n$-dimensional Lebesgue volume. This is an equality for the complex values of $f$, not a sub-mean inequality for its modulus or an average just over the distinguished boundary.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the factors are open balls in the complex plane and their product is the polydisc.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the complex derivative exists at every point of a neighborhood of the closed product.
- [Iterated integral over a polydisc](../hartogs-theorem-on-separate-analyticity/hartogs-polydisc-integral.md): the equal-radius real-valued convention explicitly iterates planar Lebesgue measure; here the radii may differ and the integral has complex values.

## Proof depends on

- [Iterated Deriv comp line](../holomorphic-functions-of-several-variables-are-a/iterated-deriv-comp-line.md): fix every coordinate but one. Restriction to the resulting complex line is complex differentiable near the closed coordinate disc.
- [Stokes’ theorem for a smooth manifold with boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): for a slice $h$ and a disc of center $c$ and radius $r$, apply Stokes to the real and imaginary parts of the one-form $\overline{z-c}\,h(z)\,dz$ on the closed disc, oriented by $dx\wedge dy$. Its derivative is $2i\,h(z)\,dx\wedge dy$ since $dh=h^{\prime}(z)\,dz$ and $d\bar z\wedge dz=2i\,dx\wedge dy$. On the positively oriented circle $\overline{z-c}=r^2/(z-c)$.
- [Taylor's theorem with Cauchy integral remainder](../../cauchy-theory/contour-integrals-and-antiderivatives/exists-taylor-remainder-circle-integral.md): order zero of the circle formula gives $\oint h(z)\,dz/(z-c)=2\pi i\,h(c)$. Combining with Stokes gives $\int_{|z-c|<r}h\,dA=\pi r^2 h(c)$. The constant function one gives the area normalization.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): a continuous function on the compact closed product is bounded, so its restriction to the finite-volume open product is integrable. Integrate in one coordinate at a time. The disc identity replaces each slice integral by its area times evaluation at its center, leaving the other variables untouched. After all coordinates this gives the displayed formula.

## Related topics

- [Sub-mean-value inequality on a polydisc](../hartogs-theorem-on-separate-analyticity/hartogs-polydisc-submean.md): the real-valued inequality assumes circle sub-mean inequalities, uses one common radius and concludes only an upper bound by an iterated integral.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=26), v4.5 (December 9, 2026), §1.2, Exercise 1.2.10, printed p. 26. Its proof is posed as an exercise; in §5.2, the proof of [Lemma 5.2.1, p. 161](https://www.jirka.org/scv/scv.pdf#page=161) uses the identity on equal-radius polydiscs to estimate point evaluation in the Bergman space. The Stokes calculation is a verification of the planar step, not a proof printed in the exercise.

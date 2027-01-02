# Cauchy's integral formula for a circle

Let $w \in \mathbb{C}$ and $R > 0$, and let $f$ be holomorphic on an open set $U \subseteq \mathbb{C}$ that contains the closed disc $\overline{D}[w, R] = \{z \in \mathbb{C} : |z - w| \le R\}$; that is, at every $z_0 \in U$ the difference quotient $(f(z) - f(z_0))/(z - z_0)$ has a limit $f'(z_0)$ as $z \to z_0$. Then

$$
f(w) = \frac{1}{2\pi i} \int_{C[w, R]} \frac{f(z)}{z - w} \, dz ,
$$

where the circle $C[w, R] = \{z : |z - w| = R\}$ is run through once counterclockwise, parametrized by $\gamma(t) = w + R e^{it}$ for $0 \le t \le 2\pi$, and the integral of a function $g$ continuous on the circle is $\int_{C[w, R]} g(z)\,dz = \int_0^{2\pi} g(\gamma(t))\,\gamma'(t)\,dt$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Closed Disc](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md)
- [Circle in the plane](../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Curve Integral circle Path](../winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md)
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): the parameter-integral definition on a smooth arc.

## Proof depends on

- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): applied to a parametrized circle.
- [Contour integrals over homotopic closed paths agree](../the-general-cauchy-theorem-and-integral-formula/contour-integrals-over-homotopic-closed-paths-agree.md)
- [Integral of the reciprocal over a circle](integral-of-reciprocal-over-circle.md)
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)

## Expansion

- Prove that a [holomorphic function](../cauchy-riemann-equations/holomorphic-function.md) is continuous (stated without proof in Lebl, 2026, §2.1, Proposition 2.1.3, p. 27).

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Theorem 3.2.15 (pp. 69–70), evaluated at the centre; Definition 3.1.3 (p. 53) and the circle parametrization on p. 56. Example 3.1.4 (p. 54), translated by $w$, gives the reciprocal integral. See §2.1.1 (pp. 26–27) for the pointwise linear approximation, Proposition 3.1.8 (pp. 57–58) for the ML estimate, and Corollary 4.5.7 (p. 112) for homotopic closed paths.
- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, Theorem 28 (p. 36): homotopy with fixed endpoints.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Theorem 4.4.1 (§4.4, pp. 71–72); Definition 4.1.1 (§4.1, p. 60); Example 4.1.9 (p. 64); Exercise 4.5.4 (§4.5, p. 75); Theorem 4.3.4 (p. 68); Proposition 2.2.5(e) (p. 27).

## Related topics

- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): the formula for closed paths homologous to zero.

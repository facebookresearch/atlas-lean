# Cauchy's integral formula for a circle

Let $w \in \mathbb{C}$ and $R > 0$, and let $f$ be holomorphic on an open set $U \subseteq \mathbb{C}$ that contains the closed disc $\overline{D}[w, R] = \{z \in \mathbb{C} : |z - w| \le R\}$; that is, at every $z_0 \in U$ the difference quotient $(f(z) - f(z_0))/(z - z_0)$ has a limit $f'(z_0)$ as $z \to z_0$. Then

$$
f(w) = \frac{1}{2\pi i} \int_{C[w, R]} \frac{f(z)}{z - w} \, dz ,
$$

where the circle $C[w, R] = \{z : |z - w| = R\}$ is run through once counterclockwise, parametrized by $\gamma(t) = w + R e^{it}$ for $0 \le t \le 2\pi$, and the integral of a function $g$ continuous on the circle is $\int_{C[w, R]} g(z)\,dz = \int_0^{2\pi} g(\gamma(t))\,\gamma'(t)\,dt$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Closed Disc](../../../not-yet-classified/amr22-problem7040/closed-disc.md)
- [Circle in the plane](../../../../Geometry/euclidean-geometry/circles-and-conics/apollonian-circle-packings/plane-circle.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Curve Integral circle Path](../winding-numbers-of-closed-piecewise-c1-paths/curve-integral-circle-path.md)
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): the parameter-integral definition on a smooth arc.

## Proof depends on

- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): applied to a parametrized circle.

## Expansion

Attach invariance of the integral under homotopy of paths, the integral of $1/(z - w)$ over a circle about $w$, and continuity at a point of complex differentiability (Beck et al., Theorem 4.3.4, p. 68, Exercise 4.5.4 and Proposition 2.2.5(e), p. 27).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §4.4, p. 71, for the disc notation, orientation and Theorem 4.4.1; p. 72 for its proof. The smooth-path integral is Definition 4.1.1 (§4.1, p. 60); the auxiliary integral of $1/(z-w)$ on a counterclockwise circle centered at $w$ is stated in Example 4.1.9 (p. 64); the calculation is posed as an exercise in §4.5, Exercise 4.5.4 (p. 75).

## Related topics

- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): the formula for closed paths homologous to zero.

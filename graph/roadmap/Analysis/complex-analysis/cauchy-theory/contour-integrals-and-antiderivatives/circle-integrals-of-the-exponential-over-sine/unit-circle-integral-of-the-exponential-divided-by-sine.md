# Unit-circle integral of the exponential divided by sine

Let $C$ be the unit circle about the origin, $|z|=1$, traversed once counterclockwise. Then

$$
\oint_C\frac{\exp(z)}{\sin(z)}\,dz=2\pi i.
$$

Here $\exp(w)=\sum_{k=0}^{\infty} w^k/k!$ and $\sin(w)=(\exp(iw)-\exp(-iw))/(2i)$. For a circle with center $a$ and radius $r$, the integral uses $z(t)=a+r\exp(it)$, $0\le t\le2\pi$, and integrates $F(z(t))z'(t)$ in the real parameter.

## Depends on

- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/apollonian-circle-packings/plane-circle.md): its center and radius specify the circle.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): integrate the parametrized integrand over one positive turn.

## Proof depends on

- [Laurent coefficients from a log-modulus fibre](../../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-coefficients-on-a-fibre.md): in one variable, at radius one and index $-1$, this extracts the reciprocal-term coefficient from the circle integral.
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): the expansion of the numerator at zero used in the coefficient calculation.

## Expansion

Attach the Laurent expansion of the reciprocal sine at zero used in Example 8.3.10 (§8.3, Example 8.3.4, p. 129, and Example 8.3.10, p. 132).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§8.3, Example 8.3.10, printed p. 132](https://matthbeck.github.io/papers/complex.pdf#page=142).
- The same text, [§4.4, p. 71](https://matthbeck.github.io/papers/complex.pdf#page=81), fixes the counterclockwise orientation of the circles; [§4.1, Definition 4.1.1, p. 60](https://matthbeck.github.io/papers/complex.pdf#page=70) gives the path integral.
- The same text, [§8.1, Example 8.1.3, p. 121](https://matthbeck.github.io/papers/complex.pdf#page=131) and [§8.3, Example 8.3.4, p. 129](https://matthbeck.github.io/papers/complex.pdf#page=139), gives the two expansions at zero.
- Pinned Mathlib references: [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"), [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"), [Circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433 "circleIntegral").

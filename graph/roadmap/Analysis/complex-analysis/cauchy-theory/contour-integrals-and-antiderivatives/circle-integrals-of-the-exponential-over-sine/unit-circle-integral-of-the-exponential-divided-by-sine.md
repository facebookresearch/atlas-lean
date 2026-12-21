# Unit-circle integral of the exponential divided by sine

Let $C$ be the unit circle about the origin, $|z|=1$, traversed once counterclockwise. Then

$$
\oint_C\frac{\exp(z)}{\sin(z)}\,dz=2\pi i.
$$

Here $\exp(w)=\sum_{k=0}^{\infty} w^k/k!$ and $\sin(w)=(\exp(iw)-\exp(-iw))/(2i)$. For a circle with center $a$ and radius $r$, the integral uses $z(t)=a+r\exp(it)$, $0\le t\le2\pi$, and integrates $F(z(t))z'(t)$ in the real parameter, where $F(z)=\exp(z)/\sin(z)$.

## Depends on

- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md): its center and radius specify the circle.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integrate the parametrized integrand over one positive turn.

## Proof depends on

- [Laurent coefficients from a log-modulus fibre](../../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-coefficients-on-a-fibre.md): in one variable, at radius one and index $-1$, this extracts the reciprocal-term coefficient from the circle integral.
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the expansion of the numerator at zero used in the coefficient calculation.

## Expansion

Attach the Laurent expansion of the reciprocal sine at zero. Lebl’s Theorem 4.4.2 gives the circle integral formula for a Laurent coefficient, but not the coefficient of $z^{-1}$ for $\exp(z)/\sin(z)$. A good expansion cites an independent source for the evaluation on $|z|=1$.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §4.1, Definition 4.1.1, p. 60; §4.4, p. 71; §8.1, Example 8.1.3, p. 121; §8.3, Examples 8.3.4 and 8.3.10, pp. 129 and 132.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), version 1.10, §1.2.1, p. 15 (sine in terms of exponentials); Proposition 2.4.6, pp. 48–49 (exponential series at zero); Definition 3.1.3, p. 53, and Remark 3.1.6, p. 56 (path integral and counterclockwise circle parametrization); Theorem 4.4.2, p. 104 (circle integral formula for Laurent coefficients).
- Pinned Mathlib references: [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"), [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"), [Circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433 "circleIntegral").

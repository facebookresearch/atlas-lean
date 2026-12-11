# Circle integral of the exponential divided by sine around $\pi$

Let $C$ be the circle of radius one centered at $\pi$, $|z-\pi|=1$, traversed once counterclockwise. Then

$$
\oint_C\frac{\exp(z)}{\sin(z)}\,dz=-2\pi i e^{\pi}.
$$

Here $\exp(w)=\sum_{k=0}^{\infty} w^k/k!$ and $\sin(w)=(\exp(iw)-\exp(-iw))/(2i)$. For a circle with center $a$ and radius $r$, the integral uses $z(t)=a+r\exp(it)$, $0\le t\le2\pi$, and integrates $F(z(t))z'(t)$ in the real parameter.

## Depends on

- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/apollonian-circle-packings/plane-circle.md): its center and radius specify the circle.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): integrate the parametrized integrand over one positive turn.

## Proof depends on

- [Laurent coefficients from a log-modulus fibre](../../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-coefficients-on-a-fibre.md): use the one-variable coefficient of degree $-1$ on the unit circle in $w=z-\pi$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivatives evaluated in the Taylor expansion of Example 8.1.7 all have value $e^\pi$ at its center.

## Expansion

Attach the exponential Taylor expansion at $\pi$, the Laurent expansion of reciprocal sine at zero, and the sine shift by $\pi$ used in Example 8.3.10 (§8.1, Example 8.1.7, pp. 122–123; §8.3, Examples 8.3.4 and 8.3.10, pp. 129 and 132).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§8.3, Example 8.3.10, printed p. 132](https://matthbeck.github.io/papers/complex.pdf#page=142).
- The same text, [§4.4, p. 71](https://matthbeck.github.io/papers/complex.pdf#page=81), fixes the counterclockwise orientation of the circles; [§4.1, Definition 4.1.1, p. 60](https://matthbeck.github.io/papers/complex.pdf#page=70) gives the path integral.
- The same text, [§8.1, Example 8.1.7, pp. 122–123](https://matthbeck.github.io/papers/complex.pdf#page=132) and [§8.3, Example 8.3.10, p. 132](https://matthbeck.github.io/papers/complex.pdf#page=142), expands the factors about $\pi$.
- Pinned Mathlib references: [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"), [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"), [Circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433 "circleIntegral"), [Sine shifted by π](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1072 "Complex.sin_sub_pi").

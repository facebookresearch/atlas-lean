# Unit-circle integral of the exponential divided by sine

Let $C$ be the unit circle about the origin, $|z|=1$, traversed once counterclockwise. Then

$$
\oint_C\frac{\exp(z)}{\sin(z)}\,dz=2\pi i.
$$

## Depends on

- [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"): the numerator.
- [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"): the denominator.
- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/apollonian-circle-packings/plane-circle.md): its center and radius specify the circle.
- [Circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433 "circleIntegral"): integration over one counterclockwise turn.

## Proof depends on

- [Residues of the exponential divided by sine at zero and $\pi$](residues-at-zero-and-pi-of-the-exponential-divided-by-sine.md): the coefficient of the reciprocal term at zero.
- [The residue as a circle integral](../../residue-theorem/residue-eq-circle-integral.md): its normalization for a counterclockwise circle.
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): the expansion of the numerator at zero used in the coefficient calculation.

## Expansion

Attach the reciprocal-sine expansion from Example 8.3.4 and the Laurent-coefficient integral formula from Corollary 8.3.9, used in Example 8.3.10 (§8.3, pp. 129, 131–132).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§8.3, Example 8.3.10, printed p. 132](https://matthbeck.github.io/papers/complex.pdf#page=142).
- The same text, [§4.4, p. 71](https://matthbeck.github.io/papers/complex.pdf#page=81), fixes the counterclockwise orientation of the circles; [§4.1, Definition 4.1.1, p. 60](https://matthbeck.github.io/papers/complex.pdf#page=70) gives the path integral.
- The same text, [§8.1, Example 8.1.3, p. 121](https://matthbeck.github.io/papers/complex.pdf#page=131) and [§8.3, Example 8.3.4, p. 129](https://matthbeck.github.io/papers/complex.pdf#page=139), gives the two expansions at zero.

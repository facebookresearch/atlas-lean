# Circle integral of the exponential divided by sine around zero and $\pi$

Let $C$ be the circle of radius three centered at $2$, $|z-2|=3$, traversed once counterclockwise. Then

$$
\oint_C\frac{\exp(z)}{\sin(z)}\,dz=2\pi i(1-e^{\pi}).
$$

## Depends on

- [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"): the numerator.
- [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"): the denominator.
- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/apollonian-circle-packings/plane-circle.md): its center and radius specify the circle.
- [Circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433 "circleIntegral"): integration over one counterclockwise turn.

## Proof depends on

- [Unit-circle integral of the exponential divided by sine](unit-circle-integral-of-the-exponential-divided-by-sine.md): the first small-circle integral in the decomposition.
- [Circle integral of the exponential divided by sine around $\pi$](circle-integral-of-the-exponential-divided-by-sine-around-pi.md): the second small-circle integral in the decomposition.
- [Cauchy's theorem for a curve minus small circles](../../residue-theorem/curve-integral-eq-sum-circle-integral.md): the outer integral equals the sum over the two small circles.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§8.3, Example 8.3.10, printed p. 132](https://matthbeck.github.io/papers/complex.pdf#page=142).
- The same text, [§4.4, p. 71](https://matthbeck.github.io/papers/complex.pdf#page=81), fixes the counterclockwise orientation of the circles; [§4.1, Definition 4.1.1, p. 60](https://matthbeck.github.io/papers/complex.pdf#page=70) gives the path integral.
- The same text, [chapter 7, equation (7.1) and Figure 7.0.1, p. 100](https://matthbeck.github.io/papers/complex.pdf#page=110), describes the split into two contours.

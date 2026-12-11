# Circle integral of the exponential divided by sine around zero and $\pi$

Let $C$ be the circle of radius three centered at $2$, $|z-2|=3$, traversed once counterclockwise. Then

$$
\oint_C\frac{\exp(z)}{\sin(z)}\,dz=2\pi i(1-e^{\pi}).
$$

Here $\exp(w)=\sum_{k=0}^{\infty} w^k/k!$ and $\sin(w)=(\exp(iw)-\exp(-iw))/(2i)$. For a circle with center $a$ and radius $r$, the integral uses $z(t)=a+r\exp(it)$, $0\le t\le2\pi$, and integrates $F(z(t))z'(t)$ in the real parameter.

## Depends on

- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/apollonian-circle-packings/plane-circle.md): its center and radius specify the circle.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): integrate the parametrized integrand over one positive turn.

## Proof depends on

- [Unit-circle integral of the exponential divided by sine](unit-circle-integral-of-the-exponential-divided-by-sine.md): the first small-circle integral in the decomposition.
- [Circle integral of the exponential divided by sine around $\pi$](circle-integral-of-the-exponential-divided-by-sine-around-pi.md): the second small-circle integral in the decomposition.
- [Winding number of a circle around an exterior point](../../winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md): Alternative formal proof input, not a step in Beck’s contour decomposition: each exterior zero contributes winding number zero.
- [Cauchy's theorem for a curve minus small circles](../../residue-theorem/curve-integral-eq-sum-circle-integral.md): Alternative formal proof input, not a step in Beck’s contour decomposition: the winding numbers of the two inner circles add to that of the outer circle at every sine zero.
- [Circle integrals of functions with simple poles](../../residue-theorem/circle-integral-eq-sum-residue-of-simple.md): Alternative formal proof input, not a step in Beck’s contour decomposition: for the kernel $z\mapsto 1/(z-b)$ with an interior point $b$, the coefficient of its single simple pole is one, so its normalized integral is one.

## Expansion

Attach the zero-set theorem for complex sine, stated by [Complex.sin_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46); Beck identifies $0$ and $\pi$ as the singularities inside this contour on p. 100. The general characterization is posed as an exercise in §3.6, Exercise 3.6.31, p. 56.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/complex.html), edition 1.6 (August 2025), [§8.3, Example 8.3.10, printed p. 132](https://matthbeck.github.io/papers/complex.pdf#page=142).
- The same text, [§4.4, p. 71](https://matthbeck.github.io/papers/complex.pdf#page=81), fixes the counterclockwise orientation of the circles; [§4.1, Definition 4.1.1, p. 60](https://matthbeck.github.io/papers/complex.pdf#page=70) gives the path integral.
- The same text, [chapter 7, equation (7.1) and Figure 7.0.1, pp. 100–101](https://matthbeck.github.io/papers/complex.pdf#page=110), splits the contour, cancels the common segment and invokes [Theorem 4.3.4, p. 68](https://matthbeck.github.io/papers/complex.pdf#page=78) to deform the pieces to circles around $0$ and $\pi$; [Example 8.3.10, p. 132](https://matthbeck.github.io/papers/complex.pdf#page=142), evaluates the two circle integrals by their Laurent coefficients.
- Pinned Mathlib references: [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"), [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"), [Circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433 "circleIntegral"), [Zeros of complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46 "Complex.sin_eq_zero_iff"), [Cauchy kernel integral at an interior point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L746 "circleIntegral.integral_sub_inv_of_mem_ball").

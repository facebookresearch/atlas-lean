# Circle integral of the exponential divided by sine around zero and $\pi$

Let $C$ be the circle of radius three centered at $2$, $|z-2|=3$, traversed once counterclockwise. Then

$$
\oint_C\frac{\exp(z)}{\sin(z)}\,dz=2\pi i(1-e^{\pi}).
$$

Here $\exp(w)=\sum_{k=0}^{\infty} w^k/k!$ and $\sin(w)=(\exp(iw)-\exp(-iw))/(2i)$. For a circle with center $a$ and radius $r$, the integral uses $z(t)=a+r\exp(it)$, $0\le t\le2\pi$, and integrates $F(z(t))z'(t)$ in the real parameter, where $F(z)=\exp(z)/\sin(z)$.

## Depends on

- [Circle in the plane](../../../../../Geometry/euclidean-geometry/circles-and-conics/descartes-and-apollonian-packings/apollonian-circle-packings/plane-circle.md): its center and radius specify the circle.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): integrate the parametrized integrand over one positive turn.

## Proof depends on

- [Unit-circle integral of the exponential divided by sine](unit-circle-integral-of-the-exponential-divided-by-sine.md): the first small-circle integral in the decomposition.
- [Circle integral of the exponential divided by sine around $\pi$](circle-integral-of-the-exponential-divided-by-sine-around-pi.md): the second small-circle integral in the decomposition.
- [Winding number of a circle around an exterior point](../../winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md): Alternative formal proof input: each exterior zero contributes winding number zero.
- [Cauchy's theorem for a curve minus small circles](../../isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md): Alternative formal proof input: the winding numbers of the two inner circles add to that of the outer circle at every sine zero.
- [Circle integrals of functions with simple poles](../../isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): Alternative formal proof input: for the kernel $z\mapsto 1/(z-b)$ with an interior point $b$, the coefficient of its single simple pole is one, so its normalized integral is one.

## Expansion

Attach the zero-set theorem for complex sine, stated by [Complex.sin_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46 "Complex.sin_eq_zero_iff"); the singularities inside this contour are $0$ and $\pi$. The proof of Lebl’s Theorem 5.3.2 gives the general decomposition into small-circle integrals. It does not evaluate either small-circle integral for $\exp(z)/\sin(z)$ or their sum on $|z-2|=3$; a good expansion cites an independent source for that evaluation.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.6, posed as an exercise in Exercise 3.6.31, p. 56; §4.1, Definition 4.1.1, p. 60; Theorem 4.3.4, p. 68; §4.4, p. 71; chapter 7, equation (7.1) and Figure 7.0.1, pp. 100–101; §8.3, Example 8.3.10, p. 132.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), version 1.10, §1.2.1, p. 15 (sine in terms of exponentials); Proposition 2.4.6, pp. 48–49 (exponential series); Definition 3.1.3, p. 53, and Remark 3.1.6, p. 56 (path integral and counterclockwise circle parametrization); Proposition 4.1.3, p. 95 (winding number on the unbounded component); Theorem 5.3.2 and its proof, p. 132 (decomposition into small-circle integrals weighted by winding numbers).
- Pinned Mathlib references: [Complex exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L62 "Complex.exp"), [Complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L28 "Complex.sin"), [Circle integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L433 "circleIntegral"), [Zeros of complex sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L46 "Complex.sin_eq_zero_iff"), [Cauchy kernel integral at an interior point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CircleIntegral.lean#L746 "circleIntegral.integral_sub_inv_of_mem_ball").

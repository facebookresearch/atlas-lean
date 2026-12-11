# Natural boundary conditions at two free endpoints

Let $L(x,y,v)$ be a smooth real Lagrangian for curves with values in $\mathbb R^m$, and set $I(u)=\int_0^1 L(x,u(x),u'(x))\,dx$. Suppose $u\in C^2([0,1];\mathbb R^m)$ is stationary among all $C^1$ curves, with no endpoint values fixed: for every $C^1$ variation $h$ the derivative of $I(u+\varepsilon h)$ at $\varepsilon=0$ is zero. Then

$$
 L_y-\frac{d}{dx}L_v=0\quad(0<x<1),\qquad
 L_v(0,u(0),u'(0))=L_v(1,u(1),u'(1))=0.
$$

In the interior equation the two gradients are evaluated along $(x,u(x),u'(x))$. The independent variable still runs from 0 to 1; it is the values of the curve that are free. At 0 and 1 the curve velocities are respectively the right and left derivatives from within the interval.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative of the Lagrangian in position](../lagrangian-partial-x.md): the one-component case.
- [Partial derivative of the Lagrangian in velocity](../lagrangian-partial-v.md): the one-component case.
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): for vector-valued curves take the gradients with respect to position and velocity.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Right derivative of the pressure](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-right-deriv.md) and [Left derivative of the pressure](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-left-deriv.md): use the one-sided derivatives of each real component at the corresponding endpoint.

## Proof depends on

- [Directional derivative from the gradient](../../../real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md) and [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): vary the position and velocity together in the direction $(h,h')$. The parameter derivative of the integrand is continuous and bounded for small variation parameter on the compact strip, giving the first variation with terms $L_y\cdot h+L_v\cdot h'$.
- [Product rule in integral form](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md) and [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): apply the scalar product rule to each pair $(L_v)_i,h_i$ and sum. The boundary term is $L_v(1)\cdot h(1)-L_v(0)\cdot h(0)$, with the gradients evaluated along $u$.
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): test each continuous component of $L_y-(L_v)'$ against compactly supported smooth functions in $(0,1)$ and use the fundamental lemma of the calculus of variations to get the interior equation. The remaining boundary expression vanishes for arbitrary endpoint values: test with $(1-x)e_i$ and $xe_i$ to isolate each endpoint and component.

## Related topics

- [Euler–Lagrange equation](../euler-lagrange-equation.md): the scalar interior result uses compactly supported variations and gives no boundary equation.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=39), §13.7, (13.66)–(13.68), printed pp. 410–412, and (13.72) with the independent endpoint variations, p. 416.
- Hunter–Nachtergaele, §13.7, first variation p. 411 and Lemma 13.34, p. 412. Pinned Mathlib’s [IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean#L205 "IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero") yields almost-everywhere vanishing; continuity of the residual and positivity of Lebesgue measure on every nonempty open interval give pointwise vanishing in the interior.
- [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L122 "intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt"): scalar interval integration by parts, with derivatives within the closed interval.

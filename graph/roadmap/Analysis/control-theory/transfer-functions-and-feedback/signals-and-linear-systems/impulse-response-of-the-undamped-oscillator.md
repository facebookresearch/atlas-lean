# Unit-impulse response of an undamped oscillator

Fix a natural angular frequency $\omega_0>0$. A unit impulse at time zero acts on an oscillator of unit mass initially at rest. Its displacement is

$$
h(t)=\begin{cases}
0 & t\le 0,\\
\sin(\omega_0 t)/\omega_0 & t>0.
\end{cases}
$$

This continuous function solves $D^2h+\omega_0^2 h=\delta_0$ in the sense of distributions. Its velocity jumps from $h'(0^-)=0$ to $h'(0^+)=1$. For each real $s>0$ its one-sided Laplace transform is

$$
H(s)=\int_0^\infty e^{-st}h(t)\,dt=\frac{1}{s^2+\omega_0^2}.
$$

## Idea

The initial velocity describes the instant just before the impulse. The impulse changes the velocity by one while leaving the position unchanged. Taking the transform with those pre-impulse data gives $(s^2+\omega_0^2)H(s)=1$. Dividing the sine transform by $\omega_0$ gives precisely this $H(s)$.

## Depends on

- [Causal impulse response of a scalar differential equation](causal-impulse-response-of-a-scalar-equation.md) specifies how to test the equation across zero.
- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md) fixes the coefficient $\omega_0^2$.
- [Derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) applies separately to the smooth extensions of the two branches at zero.
- [Laplace transform with a given value](../../../harmonic-analysis/integral-transforms/laplace-transform/has-laplace.md) applies to the displacement.

## Proof depends on

- [Laplace transform of a causal second derivative](laplace-transform-of-a-causal-second-derivative.md) accounts for the impulse in $D^2h$ at the jump in velocity.
- [Integral against a scalar point mass](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md) gives $\mathcal L\delta_0(s)=1$ by evaluation at zero.
- [One-sided Laplace transform of a sine](one-sided-laplace-transform-of-a-sine.md) identifies the transform of the positive-time branch after scaling.
- [Uniqueness on a real Laplace ray](../../../harmonic-analysis/integral-transforms/uniqueness-of-laplace-and-mellin-transforms/uniqueness-on-a-real-laplace-ray.md) identifies the continuous inverse of exponential order, including its value at zero.

## Related topics

- [Transfer function of an undamped oscillator](../../../ordinary-differential-equations/mechanical-and-engineering-models/undamped-oscillator-response/transfer-function-of-an-undamped-oscillator.md) uses the same $H(s)$ to relate the transforms of the input and the displacement for an oscillator starting from rest.

## Sources

Lebl treats the impulse under an integral (§6.4.2, p. 314). The test-function formulation of $D^2h+\omega_0^2h=\delta_0$ is our interpretation of the velocity jump described in Remark 6.4.2.

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.4.3, Example 6.4.2, equation (6.3) and Remark 6.4.2, p. 316, for the response and the initial velocity convention. See §6.1.1, Theorem 6.1.1, p. 295, for scaling and §6.1.2, Theorem 6.1.3, p. 297, for uniqueness.
- Haynes Miller, [*The Laplace transform and generalized functions*](https://ocw.mit.edu/courses/18-03-differential-equations-spring-2010/916ffb3f993faa81d4f51fddd18ef591_MIT18_03S10_chapter_21.pdf), MIT 18.03, Spring 2010, §21.7, pp. 110–111, for the change of velocity caused by an impulse of prescribed strength.

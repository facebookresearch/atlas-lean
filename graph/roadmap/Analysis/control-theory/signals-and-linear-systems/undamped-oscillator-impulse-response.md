# Unit-impulse response of an undamped oscillator

Let $\omega_0>0$ be the natural angular frequency of the oscillator. The function

$$ h(t)=\begin{cases}0,&t\le0,\\ \sin(\omega_0t)/\omega_0,&t>0.\end{cases} $$

is a causal impulse response of $D^2+\omega_0^2$. Its one-sided Laplace transform at real $s>0$ is $H(s)=1/(s^2+\omega_0^2)$. The displacement is continuous at zero, but the velocity jumps there: the zero initial velocity in the equation refers to $h'(0^-)$, not to a two-sided derivative at zero.

## Depends on

- [Causal impulse response of a scalar differential equation](causal-impulse-response-of-a-scalar-equation.md)
- [Natural angular frequency of the forced-oscillator convention](../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Laplace transform with a given value](../../harmonic-analysis/integral-transforms/laplace-transform/has-laplace.md): this ordinary-signal transform applies to the displacement $h$.
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the initial velocity uses the derivative of the pre-impulse branch.

## Proof depends on

- [Integral against a scalar point-mass measure](../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md): the impulse contributes its full endpoint mass: $t\mapsto\mathbf 1_{[0,\infty)}(t)e^{-st}$ is bounded for $s>0$ and has value $1$ at zero.

## Expansion

Attach the causal second-derivative transform rule with pre-impulse data, the sine transform pair (Table 6.1, p. 295), and one-sided uniqueness for inversion (Theorem 6.1.3, p. 297) used in Lebl, §6.4.3, Example 6.4.2, p. 316.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.4.3, Example 6.4.2, equation (6.3) and Remark 6.4.2, p. 316; §6.4.2, pp. 314–315 (the endpoint mass and its transform); §6.1.1, Table 6.1, p. 295 (sine transform), and §6.1.2, Theorem 6.1.3, p. 297 (uniqueness).

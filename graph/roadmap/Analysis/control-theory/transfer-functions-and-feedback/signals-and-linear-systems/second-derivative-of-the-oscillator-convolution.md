# Second derivative of the oscillator convolution

Let $\omega_0>0$ and let $h$ be zero for $t\le 0$ and $\sin(\omega_0 t)/\omega_0$ for $t>0$. Let $f$ be a continuous real input on $[0,\infty)$, extended by zero for $t<0$. Write

$$
x(t)=(f*h)(t)=\int_0^t f(\tau)h(t-\tau)\,d\tau
\qquad(t\ge 0).
$$

For $t>0$, the ordinary second derivative of $x$ is given by convolution with the distributional second derivative of $h$.

$$
x''(t)=(f*D^2h)(t)
=(f*\delta_0)(t)-\omega_0^2\int_0^t f(\tau)h(t-\tau)\,d\tau.
$$

Here $D^2h=\delta_0-\omega_0^2 h$ on the whole line. The point mass in this expression has weight one.

## Idea

At the first differentiation the moving endpoint contributes $f(t)h(0)=0$. At the second it contributes $f(t)h'(0^+)=f(t)$. This is precisely the part of the convolution that would disappear if we used only the ordinary second derivative on positive times.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) gives the ordinary convolution integral.
- [Causal convolution with a unit impulse](causal-convolution-with-a-unit-impulse.md) defines $(f*\delta_0)(t)$ as the integral of $f(t-r)$ against the point mass at $r=0$ over the closed interval $[0,t]$.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md) specifies the input regularity on the half-line.
- [Derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) applies to the displacement for $t>0$.
- [Action of a differential operator on distributions](../../../distributions/distributional-derivatives/action-of-a-differential-operator-on-distributions.md) gives the meaning of $D^2h$ on the whole line.
- [Causal impulse response of a scalar differential equation](causal-impulse-response-of-a-scalar-equation.md) specifies how to interpret the differential operator across zero.

## Proof depends on

- [Unit-impulse response of an undamped oscillator](impulse-response-of-the-undamped-oscillator.md) gives the jump in velocity and the identity for $D^2h$.
- [Causal convolution with a unit impulse](causal-convolution-with-a-unit-impulse.md) evaluates the endpoint term $(f*\delta_0)(t)$ as $f(t)$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.4.3, p. 316, the differentiation of the convolution after Remark 6.4.2 and the footnote on the Leibniz rule and the impulse in the second derivative. See §6.4.2, p. 314, for convolution with the point mass.

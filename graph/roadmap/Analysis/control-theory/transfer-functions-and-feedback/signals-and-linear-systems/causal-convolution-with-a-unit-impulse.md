# Causal convolution with a unit impulse

Let $f:[0,\infty)\to\mathbb R$ be continuous and extend it by zero to negative times. Let $\delta_0$ be the unit point mass at zero. For each $t\ge 0$,

$$
(f*\delta_0)(t)=\int_{[0,t]} f(t-r)\,d\delta_0(r)=f(t).
$$

The interval is closed at both ends. In particular, at $t=0$ the integral over the singleton $\{0\}$ gives $f(0)$.

## Idea

The integration variable $r$ is the delay. The impulse puts all its mass at delay zero, so the only input value sampled is the current one.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md) applies to the input on the nonnegative half-line.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) with respect to the unit point mass gives the measure integral.

## Proof depends on

- [Integral against a scalar point mass](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md) evaluates the bounded integrand restricted to the closed interval at the atom. Real values can be viewed as complex values with zero imaginary part.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.4.2, p. 314, the closed-endpoint convention, its footnote and the displayed convolution identity. See also §6.4.3, p. 316, for the application to an oscillator.

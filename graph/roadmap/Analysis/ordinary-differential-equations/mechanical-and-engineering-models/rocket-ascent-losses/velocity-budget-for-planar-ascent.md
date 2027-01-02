# Gravity and drag losses in rocket ascent

This node covers the velocity budget of a rocket in planar flight. Let $m(t) > 0$ be continuously differentiable and nonincreasing on
$[0, t_b]$, let the thrust along the velocity be $T = -v_e\,\dot m$ with constant exhaust speed $v_e > 0$, and let the speed $v$ satisfy

$$\dot v = \frac{T - D(t)}{m(t)} - g\sin\gamma(t)$$

with drag $D \ge 0$, constant gravitational acceleration $g > 0$ and flight-path angle $\gamma$, all continuous. Then

$$v(t_b) - v(0) = v_e\ln\frac{m(0)}{m(t_b)} - \int_0^{t_b} g\sin\gamma\,dt - \int_0^{t_b}\frac{D}{m}\,dt,$$

so the ideal increment is reduced by the gravity loss and the drag loss, both nonnegative when $0 \le \gamma \le \pi/2$.

## Depends on

- [Tangential speed equation for planar ascent](tangential-speed-equation.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Derivative of the real logarithm of a function](derivative-of-the-real-logarithm-of-a-function.md)
- [Continuity on a closed interval gives interval integrability](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/interval-integrability-from-continuity-on-the-segment.md): the continuous loss rates $g\sin\gamma$ and $D/m$, and their sum, are interval-integrable on $[0,t_b]$ since $m$ is positive.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Additivity of the oriented interval integral](additivity-of-interval-integration.md): the integral of $g\sin\gamma+D/m$ splits into the gravity and drag losses.
- [The logarithm of a ratio is a difference of logarithms](../../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/log-ratio-eq-log-sub-log.md)
- [Nonnegativity of sine on the closed upper semicircle](sine-on-the-closed-upper-semicircle.md)
- [Nonnegativity of an integral on an ordered interval](nonnegativity-of-an-integral-on-an-ordered-interval.md)

## Expansion

The lecture below integrates the vertical case only. A full expansion should establish the integrated identity for continuous, varying $\gamma$ on $[0,t_b]$ with $t_b\ge0$, including the zero-length interval. It should record the sign of the drag loss under $D\ge0$ and the sign of the gravity loss under the stated angle bound. The [ideal increment without external forces](../../../../Physics/classical-mechanics/flight-and-spaceflight/rocket-and-electric-propulsion/velocity-increment-eq-log.md) is a separate result. Steering optimization is outside this statement.

## Sources

- R. Noomen, [*Flight and Orbital Mechanics*, AE2-104, lecture hours 25 and 26, “Launchers”](https://ocw.tudelft.nl/wp-content/uploads/AE2104-Orbital-Mechanics-Slides_13.pdf#page=40), TU Delft, 1 October 2012, slides 39–40 for the tangential equation and slide 41 for its vertical specialization and the two loss terms.
- For flight performance and gravity losses: G. P. Sutton and O. Biblarz, *Rocket Propulsion Elements*, 7th edition, Wiley, 2000 (not read; unverified).

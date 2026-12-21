# Poincaré–Lindstedt frequency of the Duffing oscillator

Consider the undamped, unforced Duffing equation with unit initial displacement and zero initial velocity:

$$
y''+y+\varepsilon y^3=0,\qquad y(0)=1,\qquad y'(0)=0.
$$

For real $\varepsilon$ sufficiently close to zero the solution $y_\varepsilon$ is defined on $\mathbb R$ and periodic. There is a choice of positive angular frequency $\omega(\varepsilon)$ with $\omega(0)=1$ such that

$$
y_\varepsilon\!\left(t+\frac{2\pi}{\omega(\varepsilon)}\right)=y_\varepsilon(t)
\quad(t\in\mathbb R),\qquad
\omega(\varepsilon)=1+\frac{3}{8}\varepsilon+O(\varepsilon^2)
\quad(\varepsilon\to0).
$$

The remainder in the frequency is bounded in absolute value by $C\varepsilon^2$ for one constant $C$ independent of $\varepsilon$ near zero.

## Depends on

- [Duffing field in the phase plane](../../../../Physics/classical-mechanics/particles-and-oscillations/hardening-duffing-oscillator/duffing-field.md)
- [Classical solution of an initial value problem](../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/solution-of-a-first-order-initial-value-problem.md)
- [Functions with a period](../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)
- [Big O along a filter](../../../asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Picard–Lindelöf theorem](../../existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [First variation and the open domain of the solution map](../../dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md)
- [Smooth dependence on initial data](../../dependence-on-initial-data/cont-diff-on-solutions.md)
- [Return time to a transversal hypersurface](../../../../Dynamics/smooth-dynamics/period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Rate of change of the Duffing energy](../../../../Physics/classical-mechanics/particles-and-oscillations/hardening-duffing-oscillator/duffing-energy-orbital.md)
- [Periodic solvability of the resonantly forced oscillator](periodic-solvability.md)
- [Orthonormality of the circle characters](../../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md)
- [Taylor’s theorem with Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- John K. Hunter, [*Lecture Notes on Asymptotics*](https://www.math.ucdavis.edu/~hunter/asymptotics/ch6.pdf#page=2), University of California, Davis, Spring 2004, Chapter 5, §5.1.1, pp. 73–75 (initial conditions, periodicity and frequency expansion), p. 77 (frequency coefficient).

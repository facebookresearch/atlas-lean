# Attraction to the Van der Pol cycle at unit parameter

For the Van der Pol equation $x''-(1-x^2)x'+x=0$, there is a periodic orbit $C$ in the position–velocity plane. Every initial state other than $(0,0)$ gives a forward trajectory approaching this same orbit:

$$\lim_{t\to\infty}\inf_{z\in C}\big\|(x(t),x'(t))-z\big\|=0.$$

The initial state $(0,0)$ instead gives the stationary solution. Lebl describes $C$ as an asymptotically stable limit cycle: trajectories starting near it spiral toward it. This differs from the zero-parameter equation $x''+x=0$, whose nonstationary phase trajectories are concentric circles, each remaining on its own circle.

## Depends on

- [Van der Pol equation in the phase plane](equation-in-the-phase-plane.md)
- [Forward solution of an autonomous ODE](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/is-forward-solution.md): the statement concerns the trajectory for increasing time from the prescribed state.
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/is-periodic-orbit.md): $C$ is the image of a nonconstant periodic solution, not an equilibrium.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md): a bounded forward orbit whose limit set contains no critical point has a periodic orbit as that limit set. The theorem alone does not identify the same cycle for different initial states.
- [For μ > 0, the modal response is an oscillation at √μ](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-of-pos.md) and [For μ ≥ 0, the modal response solves q″ + μ q = 0 with its data](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-solves.md): for the zero-parameter comparison, the linear restoring coefficient in the modal equation is one.
- [Variation of constants on a compact interval](../../../../Analysis/ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): uniqueness for the linear comparison identifies its trajectory for each initial position and velocity with the corresponding harmonic motion.

## Expansion

Justify forward existence and boundedness for every nonzero initial state, exclusion of the origin from its limit set, and identification and stability of the common cycle asserted for this oscillator after Theorem 8.4.1 in Lebl, §8.4, p. 374.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §8.4, Example 8.4.1 and Figure 8.10, p. 373 (the choice $\mu=1$ and the contrast with $\mu=0$); p. 374, opening paragraph (stability of the cycle) and the paragraph applying Theorem 8.4.1 immediately before Example 8.4.2 (all nonzero initial states and the exceptional equilibrium).

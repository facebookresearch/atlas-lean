# Periodic solutions of $x'=y+y^2 e^x$, $y'=x$

Consider the autonomous system on the real plane

$$
\frac{dx}{dt}=y+y^2 e^x,\qquad \frac{dy}{dt}=x.
$$

Its only periodic solutions are the two constant ones, $(x(t),y(t))=(0,0)$ and $(x(t),y(t))=(0,-1)$.

## Depends on

- [Is Periodic Orbit](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md): a closed trajectory is the image of a nonconstant periodic solution.
- [Power series of the exponential function](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the exponential here is real.

## Proof depends on

- [Divergence of a vector field](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md): the coordinate divergence is $y^2 e^x$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiating $e^x$ in the first component.
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): Lebl applies the divergence test on the entire plane.

## Expansion

Attach the Bendixson–Dulac test allowing divergence to vanish on a line, the simple connectivity of the plane, and the positivity of the exponential used in Lebl, §8.4, Theorem 8.4.2 and Example 8.4.3, p. 376.

## Related topics

- [Strict-sign Bendixson criterion for planar systems](strict-sign-bendixson-criterion.md): the strict-sign version does not cover the zeros on the $x$-axis.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §8.2, Example 8.2.2, p. 359 (the two equilibria); §8.4, Example 8.4.3 and the paragraph immediately following it, p. 376 (exclusion of nonconstant closed trajectories, not of constant solutions).

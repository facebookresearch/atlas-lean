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

- Prove that the critical points of the system are exactly $(0,0)$ and $(0,-1)$ (Lebl, 2026, version 6.11, Section 8.2, Example 8.2.2, p. 359).
- Prove that for each critical point the constant function with that value is a solution (used without proof in Lebl, 2026, version 6.11, Section 8.4, paragraph after Example 8.4.3, p. 376).
- Prove that the value of every constant solution is a critical point (not covered in Lebl, 2026, version 6.11, Section 8.4).
- Prove that the divergence of the vector field $(y+y^2e^x,\,x)$ is $y^2e^x$ (Lebl, 2026, version 6.11, Section 8.4, Example 8.4.3, p. 376).
- Prove that $y^2e^x>0$ at every point of the plane off the line $y=0$ (stated without proof in Lebl, 2026, version 6.11, Section 8.4, Example 8.4.3, p. 376).
- Prove the Bendixson–Dulac theorem: if $R$ is a simply connected region and the divergence of the vector field is positive on $R$ except on isolated points or curves, or negative on $R$ except on isolated points or curves, then the system has no closed trajectory in $R$ (stated without proof in Lebl, 2026, version 6.11, Section 8.4, Theorem 8.4.2, p. 376).
- Prove that the plane is simply connected (stated without proof in Lebl, 2026, version 6.11, Section 8.4, Example 8.4.3, p. 376).
- Prove that a nonconstant periodic solution has a closed trajectory (stated without proof in Lebl, 2026, version 6.11, Section 8.4, paragraph after Example 8.4.3, p. 376).

## Related topics

- [Strict-sign Bendixson criterion for planar systems](strict-sign-bendixson-criterion.md): the strict-sign version does not cover the zeros on the $x$-axis.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §8.2, Example 8.2.2, p. 359 (the two equilibria); §8.4, Example 8.4.3 and the paragraph immediately following it, p. 376 (exclusion of nonconstant closed trajectories, not of constant solutions).

# Quadratic energy balance in the Liénard plane

Let $t\mapsto (x(t),y(t))$ solve $\dot x=y-f(x)$, $\dot y=-x$, where $f\in C^1(\mathbb R)$ and $f(0)=0$. At every time of the solution, the quadratic energy changes at the rate

$$
\frac{d}{dt}\left(\frac{x(t)^2+y(t)^2}{2}\right)=-x(t)f(x(t)).
$$

## Depends on

- [Planar Liénard system with linear restoring term](planar-lienard-system.md)
- [Maximal MIntegral Curve](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mintegral-curve.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Tellegen's theorem in matrix form](../../../../Physics/electromagnetism-and-circuits/circuit-theory/tellegen-s-theorem-and-branch-power-balance/branch-power-eq-node-power.md): zero node injection gives the branch-power sum in (7.24).
- [The stored energy changes at the capacitor and inductor power](../../../../Physics/electromagnetism-and-circuits/circuit-theory/energy-balance-of-rlc-networks/has-deriv-at-stored-energy.md)

## Expansion

Attach the rescaling of the circuit balance for an arbitrary resistor characteristic in (7.23)–(7.25) to the Liénard energy identity (7.27), Teschl, §7.2, pp. 215–216.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=227), AMS Graduate Studies in Mathematics 140, author's preliminary version, §7.2, pp. 215–216, the circuit system (7.23), power balance (7.24)–(7.25), and their scaled form (7.26)–(7.27).

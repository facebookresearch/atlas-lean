# Uniqueness and attraction from nonzero states

For $x'=y-f(x)$, $y'=-x$, assume the inner and outer sign conditions, oddness and the extra monotonicity condition beyond $\alpha=\beta$. Then the nonconstant periodic orbit is unique as an orbit image $\Gamma$. Every solution starting at any point other than $(0,0)$ approaches it in forward time:

$$\lim_{t\to\infty}\inf_{z\in\Gamma}\|(x(t),y(t))-z\|=0.$$

The origin itself remains at rest. The conclusion is convergence to the orbit as a set, not convergence to a prescribed phase on it.

## Depends on

- [Local flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [Inner and outer sign conditions](inner-and-outer-sign-conditions.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)

## Proof depends on

- [Existence of an encircling periodic orbit](existence-of-an-encircling-periodic-orbit.md)
- [Energy change in a half-return](energy-change-in-a-half-return.md)
- [Finite axis hits of a right-half-plane excursion](finite-axis-hits-of-a-right-half-plane-excursion.md)
- [Continuous dependence on initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-locally-lipsc.md): after the successive crossings approach the closing height, pass from axis points to the intervening arcs.
- [Strict decrease of the half-return energy change](strict-decrease-of-the-half-return-energy-change.md)
- [Monotone convergence of unsigned axis heights](monotone-convergence-of-unsigned-axis-heights.md)

## Expansion


For continuously differentiable damping, the strict energy comparison and the monotone convergence of unsigned crossing heights establish the unique closing height and convergence at the axis crossings. To finish the attraction argument, show that the crossing times tend to infinity and use continuous dependence to control the distance to the periodic orbit uniformly along each intervening arc.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=230), author’s preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, Theorem 7.8, second assertion and proof, p. 219; condition (iv) on p. 216 and (7.28)–(7.31), pp. 218–219.

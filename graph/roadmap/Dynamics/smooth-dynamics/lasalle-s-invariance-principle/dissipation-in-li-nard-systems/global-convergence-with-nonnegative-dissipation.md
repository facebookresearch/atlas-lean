# Global convergence with nonnegative Liénard dissipation

For $f\in C^1(\mathbb R)$ with $f(0)=0$, consider the equation $\dot x=y-f(x)$, $\dot y=-x$. Assume that

$$
u f(u)\ge0\quad(u\in\mathbb R),\qquad u f(u)>0\quad(0<|u|<r)
$$

for some $r>0$. For every initial point in $\mathbb R^2$, the solution tends to $(0,0)$ as $t\to+\infty$.

## Depends on

- [Planar Liénard system with linear restoring term](planar-lienard-system.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Maximal MIntegral Curve](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mintegral-curve.md)

## Proof depends on

- [Quadratic energy balance in the Liénard plane](quadratic-energy-balance.md)
- [LaSalle's invariance principle](../lasalle.md)

## Expansion

Attach the constant-energy orbit argument from the proof of Theorem 7.5, §7.2, p. 216, which excludes every positive-radius circle under the stated sign assumptions.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=227), AMS Graduate Studies in Mathematics 140, author's preliminary version, §7.2, p. 216, Theorem 7.5 following (7.26)–(7.27); the proof invokes §6.6, Theorem 6.14, p. 202.

# Scalar equation for the transverse variations of the two branches

Let $\Phi$ denote the flow of a smooth planar field $f$. Use the signed displacement $\Delta_a$ at a regular point $a$ of a homoclinic orbit $\gamma(t)=\Phi(t,a)$ to a hyperbolic saddle. Fix a phase offset $t_0$. The perturbed equation is

$$
\dot x=f(x)+\varepsilon g(t-t_0,x,\varepsilon),
$$

with $f,g$ smooth and $g$ of period $2\pi$ in its first argument. Let $X^-(t,\varepsilon)$ and $X^+(t,\varepsilon)$ be the trajectories starting at time zero at the local unstable and stable intersections, respectively, with the normal line through $a$. The branches are those of the continued periodic orbit in the extended system.

At fixed time $t$ write

$$
v^\pm(t)=\left.\partial_\varepsilon X^\pm(t,\varepsilon)\right|_{\varepsilon=0},
\qquad y^\pm(t)=\det\big(f(\gamma(t)),v^\pm(t)\big).
$$

With $A(t)=Df(\gamma(t))$ and $b(t)=g(t-t_0,\gamma(t),0)$, the variations satisfy

$$
\begin{aligned}
\dot v^\pm(t)&=A(t)v^\pm(t)+b(t),\\
\dot y^\pm(t)&=\operatorname{div} f(\gamma(t))\,y^\pm(t)
                 +\det\big(f(\gamma(t)),b(t)\big).
\end{aligned}
$$

The initial values of $v^\pm$ come from the moving intersections, not from a fixed initial condition. The signed displacement satisfies

$$
\partial_\varepsilon\Delta_a(t_0,0)=\det\big(f(a),v^-(0)-v^+(0)\big).
$$

## Depends on

- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)
- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Periodic orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Maximal flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Planar determinant](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)

## Proof depends on

- [Parameter-dependent local charts for the stable and unstable manifolds of a periodic orbit](../phase-tracking-at-periodic-orbits/local-manifold-charts-for-a-parameter-family.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [The differential of a nonlinear ODE with respect to its initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=347), Graduate Studies in Mathematics 140, American Mathematical Society, 2012. Numbering follows the author’s preliminary version: §13.3, pp. 334–336, (13.10), (13.12)–(13.17), and Problem 13.1, p. 337, for the determinant identity posed there as an exercise. For parameter dependence see §2.4, Theorem 2.11, pp. 47–48, and §12.3, Theorem 12.10, p. 321.

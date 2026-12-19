# One-sided integral formulas for the transverse branch variations

In the signed-displacement setting, let $\Phi$ be the flow of a smooth planar field $f$ and let $\gamma(t)=\Phi(t,a)$ be a homoclinic orbit to a hyperbolic saddle, with $f(a)\ne0$. Fix a phase offset $t_0$ and use the smooth perturbation $\varepsilon g(t-t_0,x,\varepsilon)$ of $\dot x=f(x)$, with $g$ of period $2\pi$ in its first argument.

Write $X^\pm(t,\varepsilon)$ for the trajectories through the local normal-line intersections at time zero, with $+$ for the stable branch of the continued periodic orbit and $-$ for its unstable branch. Let

$$
y^\pm(t)=\det\!\left(f(\gamma(t)),\left.\partial_\varepsilon X^\pm(t,\varepsilon)\right|_{\varepsilon=0}\right).
$$

For each fixed $t\in\mathbb R$ the following improper integrals converge and give the two variations:

$$
y^\pm(t)=\int_{\pm\infty}^{t}
\exp\!\left(\int_s^t \operatorname{div}f(\gamma(r))\,dr\right)
\det\!\big(f(\gamma(s)),g(s-t_0,\gamma(s),0)\big)\,ds.
$$

The lower endpoint tends to $+\infty$ for the stable branch and to $-\infty$ for the unstable branch. Both integrals use oriented limits.

## Depends on

- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)
- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Periodic orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Maximal flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Planar determinant](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Scalar equation for the transverse variations of the two branches](scalar-equation-for-the-branch-variations.md)
- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [Bounded first-order variation on the stable and unstable tails](bounded-first-variations-on-the-homoclinic-tails.md)
- [Parameter-dependent local charts for the stable and unstable manifolds of a periodic orbit](../phase-tracking-at-periodic-orbits/local-manifold-charts-for-a-parameter-family.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Decaying data for the homoclinic variational equation and its adjoint](decaying-data-for-the-variational-equation-and-its-adjoint.md): for the boundary term with its integrating factor at each end.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=348), Graduate Studies in Mathematics 140, American Mathematical Society, 2012. Numbering follows the author’s preliminary version: §13.3, pp. 335–337, (13.12)–(13.17), Lemma 13.3 and the two integral formulas (13.20); for finite-interval variation of constants, §3.4, Theorem 3.12, (3.97), p. 84.

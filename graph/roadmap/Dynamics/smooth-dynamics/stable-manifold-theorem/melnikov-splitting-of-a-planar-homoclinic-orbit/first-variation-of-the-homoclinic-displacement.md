# The homoclinic Melnikov integral is the first variation of signed splitting

Let $\Phi$ be the flow of a smooth planar field $f$ and $\gamma(s)=\Phi(s,a)$ a nonconstant orbit tending to the same hyperbolic saddle in both time directions. Fix the regular point $a=\gamma(0)$. For each phase offset $t_0$ consider

$$
\dot x=f(x)+\varepsilon g(\tau-t_0,x,\varepsilon),\qquad \dot\tau=1,
$$

where $g$ is smooth and $2\pi$-periodic in its first argument. Let $\Delta_a$ be the signed displacement on the normal line through $a$ in the section $\tau=0$, with unstable minus stable and the unnormalized normal $(-f_2(a),f_1(a))$. Let $M_a$ be the homoclinic Melnikov integral with forcing evaluated at $g(s-t_0,\gamma(s),0)$. Then

$$
\partial_\varepsilon\Delta_a(t_0,0)=M_a(t_0).
$$

This is the coefficient of first order at $\varepsilon=0$, not an identity between the integral and the full displacement at nonzero $\varepsilon$.

## Depends on

- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)
- [Homoclinic Melnikov integral with a phase shift](homoclinic-melnikov-integral.md)
- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Maximal flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Scalar equation for the transverse variations of the two branches](scalar-equation-for-the-branch-variations.md)
- [One-sided integral formulas for the transverse branch variations](one-sided-integrals-for-the-branch-variations.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=348), Graduate Studies in Mathematics 140, American Mathematical Society, 2012. Numbering follows the author’s preliminary version: §12.4, (12.44), p. 324, for the normal convention; §13.3, pp. 334–337, (13.10), (13.12)–(13.14) and (13.20)–(13.22), especially (13.21).

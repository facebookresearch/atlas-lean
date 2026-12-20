# Flow-direction simple zero of the transverse component in a regular period annulus

Fix a forcing phase $t_0$ and a resonant point $a$, with $mT=nP(a)$, in a regular period annulus of the unperturbed smooth planar field. Here the one-period shear is nonzero: $\alpha(P(a))\ne0$. If

$$M(t_0,a)=0,\qquad D_xM(t_0,a)[f(a)]\ne0,$$

then for all sufficiently small $\varepsilon$ an $mT$-periodic solution persists near the orbit through $a$, with initial position at phase $t_0$ tending to $a$. This is a scalar test in the **flow direction**; it neither requires $N(t_0,a)=0$ nor asserts orbital stability.

## Depends on

- [Return displacement over a common forcing and orbit period](resonant-fixed-time-displacement.md)
- [The two Melnikov integrals for a periodically forced resonant orbit](melnikov-components-at-a-forcing-phase.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Linearization of the resonant return displacement in the moving frame](state-and-parameter-derivatives-of-the-displacement.md): split the vector displacement in the fixed basis $f(a),Jf(a)$. Its tangential component has nonzero derivative $n\alpha(P(a))$ in the transverse state coordinate $v$.
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): solve the tangential equation for $v=v(u,\varepsilon)$, with $v(u,0)=0$ since the entire unperturbed orbit returns after $L$. The normal component is taken in the fixed basis at $a$, not the moving basis along the orbit. After division by $\varepsilon$, (12.77) gives its base-point value $M(t_0,a)$, and (12.78) gives its $u$-derivative $D_xM(t_0,a)[f(a)]$ at a zero. The scalar implicit function theorem continues that zero.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for the smooth family, division of the reduced normal equation by the parameter extends through zero by the integral of its parameter derivative along a segment.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the reduced normal equation is smooth in $(u,\varepsilon)$ before division; on a compact neighbourhood its averaged parameter derivative is continuously differentiable, as required for the second implicit-function step.

## Related topics

- [Lyapunov–Schmidt reduction to a scalar equation near a zero of F](../../../Analysis/partial-differential-equations/lyapunov-schmidt-reduction-for-turing-pattern-br/lyapunov-schmidt-scalar.md): the abstract reduction splits the kernel coordinate from a complementary variable. Here the nonzero shear specifies which actual coordinate can be solved first.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=338), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140 (2012), §12.5, Theorem 12.14 and (12.74)–(12.78), p. 329. The directions in the source coordinates are fixed on p. 325 in (12.47).

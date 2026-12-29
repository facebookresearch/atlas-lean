# Spatial simple zero of both components in an isochronous period annulus

Suppose the smooth planar unperturbed field has an isochronous annulus: all its orbits there have the same period $P$. In the time-periodic perturbation suppose $L=mT=nP$, fix $t_0$, and let $a$ be in the annulus. If

$$M(t_0,a)=N(t_0,a)=0,\qquad D_x\big(M(t_0,x),N(t_0,x)\big)\big|_{x=a}\text{ is invertible},$$

then for all sufficiently small $\varepsilon$ the perturbed equation has an $L$-periodic solution whose initial position at that phase tends to $a$ as $\varepsilon\to0$. The Jacobian is in the two spatial coordinates, not in space and forcing phase.

## Depends on

- [Return displacement over a common forcing and orbit period](resonant-fixed-time-displacement.md)
- [The two Melnikov integrals for a periodically forced resonant orbit](melnikov-components-at-a-forcing-phase.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Linearization of the resonant return displacement in the moving frame](state-and-parameter-derivatives-of-the-displacement.md): the unperturbed time-$L$ map is the identity throughout the annulus. At zero perturbation the first variation is $N f+M Jf$. At a common zero, derivatives of the basis vectors make no contribution, so the vector-valued first variation has invertible spatial derivative.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): divide the displacement by $\varepsilon$, using $\Delta(x,0)=0$. Its extension to $\varepsilon=0$ is the average $\int_0^1\partial_\varepsilon\Delta(x,s\varepsilon)\,ds$ taken over $s$, with value $\partial_\varepsilon\Delta(x,0)$ at zero.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): for the smooth family, continuous derivatives of this integrand are bounded on a compact parameter neighborhood times the unit interval. This gives differentiability of the extended reduced displacement.
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): use the two spatial unknowns at fixed forcing phase to continue the zero of the reduced displacement. For nonzero perturbation it is a fixed point of the return map.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=338), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140 (2012), §12.5, Theorem 12.13, p. 329, using (12.65)–(12.73), pp. 327–328; §12.4, p. 323, for regularization of the displacement.

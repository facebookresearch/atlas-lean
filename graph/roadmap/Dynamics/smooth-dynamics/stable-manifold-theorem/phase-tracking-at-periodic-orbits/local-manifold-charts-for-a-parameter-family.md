# Parameter-dependent local charts for the stable and unstable manifolds of a periodic orbit

Let $f(x,\lambda)$ be a $C^k$ family of autonomous vector fields, $k\ge1$, with a hyperbolic nonconstant periodic orbit through $x_0$ when $\lambda=0$. For parameters near zero choose a continued periodic point $x_0(\lambda)$ smoothly to class $C^k$, with $x_0(0)=x_0$. The local stable and unstable manifolds of the continued orbit have parameter-dependent graph charts: at phase $t_0$ a point is written

$$\Phi(t_0,x_0(\lambda),\lambda)+a_\lambda+h^\sigma(t_0,a_\lambda;\lambda),\qquad a_\lambda=\Pi_\lambda(t_0,0)P^\sigma(\lambda)a.$$

Here $a$ ranges near zero in the corresponding reference spectral subspace at parameter zero, $P^\sigma(\lambda)$ projects onto the continued stable or unstable spectral subspace at the base phase, and $\Pi_\lambda$ is the variational transport along the continued orbit. The graph functions in these local manifold charts are of class $C^k$. No common period or global graph parametrization for all $\lambda$ is asserted.

## Depends on

- [Return time to a transversal hypersurface](../../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Fixed-phase exponential tracking set](fixed-phase-tracking-set.md)
- [Whole-orbit exponential tracking set](whole-orbit-tracking-set.md)
- [Hyperbolic linear map](../is-hyperbolic-linear.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Linear Solution Operator](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/linear-solution-operator.md)
- [Spectral projector onto a generalized eigenspace](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/projector.md): sum the monodromy projectors for the contracting or expanding multipliers, keeping conjugate pairs together to obtain the real projection $P^\sigma(\lambda)$.
- [Complex eigenvalues of a real linear map](../complex-eigenvalues.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Periodic orbit of an autonomous field](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Maximal flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)

## Proof depends on

- [Continuing a periodic point on a transverse section](continuation-on-a-transverse-section.md)
- [Differentiability in the initial point](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-fderiv-at-solutions-initial.md)
- [Neutral direction of the time-period map](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/linearized-stability-along-periodic-orbits/neutral-direction-of-the-time-period-map.md)
- [Floquet transformation to a constant-coefficient system](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/floquet-transformation-to-a-constant-coefficient-system.md)
- [Real Floquet factorization with twice the period](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/real-floquet-factorization-with-twice-the-period.md): use real coordinates for the graph equation.
- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [Exponential bounds for the weighted half-line graph kernel](weighted-half-line-graph-kernel.md): for the shifted generator, a backward bound that covers the neutral flow direction.
- [Half-line integral equation for a stable graph](half-line-graph-equation.md)
- [Uniform contraction and parameter continuity for the graph equation](graph-contraction-with-parameters.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Iteration with a convergent parameter sequence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/iteration-with-a-convergent-parameter-sequence.md): in the derivative iteration, the curve from the preceding iteration is a varying input.
- [The stable and unstable manifolds of the orbit are invariant unions of phase fibers](transport-of-the-phase-fibers.md): use a phase and transported transverse spectral coordinates to describe the manifold near the orbit.
- [Local fixed-phase fibers are tangent to the contracting or expanding directions](local-fibers-and-their-tangent-spaces.md): for each parameter the local fiber is tangent to its stable or unstable linear subspace; the parameter version also needs the graph construction with parameters.

## Expansion

The weighted kernel bounds are for a fixed generator. Supply estimates uniform in the phase and parameter for the shifted kernels and weighted remainders on a common small ball. Attach the $C^k$ parameter-differentiation step for the weighted graph equation, beyond continuous dependence. Compare Teschl, §9.4, Theorem 9.18 and its proof, pp. 273–274, with the parameter argument cited before Theorem 12.10, p. 321.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=332), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.3, Theorem 12.10 and (12.26), p. 321. Compare the periodic-point continuation in Lemma 12.7, p. 319, and the fixed-point parameter argument of Theorem 9.6, p. 260.
- Gerald Teschl, same edition, [§3.6, Corollaries 3.16 and 3.18, (3.126)–(3.128), p. 93](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=104), for the real factorization and Floquet coordinates; [§12.1, (12.8), p. 316](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=327), for the neutral flow direction.
- Gerald Teschl, same edition, [§9.2, (9.14)–(9.15) and proof of Theorem 9.3, pp. 257–258](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=268), for the half-line equation and the exponential change of variables after (9.19); [§12.3, (12.13)–(12.17) and proof of Theorem 12.8, pp. 319–320](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=330), for the use of §9.2 with a periodic remainder at a fixed phase.
- Gerald Teschl, same edition, [§9.4, Theorem 9.11, pp. 268–269](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=279), for continuity, and [Theorem 9.18, (9.56)–(9.61) and proof, pp. 273–274](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=284), for parameter differentiation under that theorem's hypotheses.

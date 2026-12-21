# Parameter-dependent local charts for the stable and unstable manifolds of a periodic orbit

Let $f(x,\lambda)$ be a $C^k$ family of autonomous vector fields, $k\ge1$, with a hyperbolic nonconstant periodic orbit through $x_0$ when $\lambda=0$. For parameters near zero choose a continued periodic point $x_0(\lambda)$ smoothly to class $C^k$, with $x_0(0)=x_0$. The local stable and unstable manifolds of the continued orbit have parameter-dependent graph charts: at phase $t_0$ a point is written

$$\Phi(t_0,x_0(\lambda),\lambda)+a_\lambda+h^\sigma(t_0,a_\lambda;\lambda),\qquad a_\lambda=\Pi_\lambda(t_0,0)P^\sigma(\lambda)a.$$

Here $a$ ranges near zero in the corresponding reference spectral subspace at parameter zero, $P^\sigma(\lambda)$ projects onto the continued stable or unstable spectral subspace at the base phase, and $\Pi_\lambda$ is the variational transport along the continued orbit. The graph functions in these local manifold charts are of class $C^k$. No common period or global graph parametrization for all $\lambda$ is asserted.

## Depends on

- [Return time to a transversal hypersurface](../../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Fixed-phase and whole-orbit exponential tracking sets](exponential-tracking-at-a-fixed-phase.md)
- [Hyperbolic linear map](../is-hyperbolic-linear.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Linear Solution Operator](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/linear-solution-operator.md)
- [Spectral projector onto a generalized eigenspace](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/projector.md): sum the monodromy projectors for the contracting or expanding multipliers, keeping conjugate pairs together to obtain the real projection $P^\sigma(\lambda)$.
- [Complex eigenvalues of a real linear map](../complex-eigenvalues.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): use a section through the reference point for periodic-point continuation: the derivative of the return map minus the identity is invertible there by transverse hyperbolicity. This chooses the center of the moving graph, not the graph itself.
- [The stable and unstable manifolds of the orbit are invariant unions of phase fibers](transport-of-the-phase-fibers.md): use a phase and transported transverse spectral coordinates to describe the manifold near the orbit.
- [Local fixed-phase fibers are tangent to the contracting or expanding directions](local-fibers-and-their-tangent-spaces.md): for each parameter the local fiber is tangent to its stable or unstable linear subspace; the parameter version also needs the graph construction with parameters.

## Expansion

Attach the parameter-dependent graph construction (compare Theorem 9.6) for the periodic variational equation in Theorem 12.10; continuation of a fixed point of the section return alone does not yield the manifold charts.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=332), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.3, Theorem 12.10 and (12.26), p. 321. Compare the periodic-point continuation in Lemma 12.7, p. 319, and the fixed-point parameter argument of Theorem 9.6, p. 260.

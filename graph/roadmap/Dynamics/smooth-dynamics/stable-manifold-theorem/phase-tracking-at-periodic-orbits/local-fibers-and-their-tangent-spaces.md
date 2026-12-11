# Local fixed-phase fibers are tangent to the contracting or expanding directions

Let $q(t)$ be a nonconstant solution of period $T>0$ of a $C^k$ autonomous vector field on an open subset of $\mathbb R^n$, $k\ge1$. Suppose its orbit is hyperbolic: the derivative of a local first return on a transverse section has no eigenvalue of modulus one. For each phase $\theta$, the local stable and unstable fibers through $q(\theta)$ are $C^k$ manifolds. Their tangent spaces there are $E^+(\theta)$ and $E^-(\theta)$, the real invariant subspaces of $M_\theta=D_x\Phi(T,q(\theta))$ whose complexifications are the sums of its generalized eigenspaces for multipliers of modulus less than and greater than one, respectively. The flow direction, whose multiplier is one, belongs to neither space.

Locally each fiber is a graph over a neighborhood of zero in its tangent space, with the correction taking values in a complementary space and satisfying $h^\sigma(\theta,0)=0$ and $D_a h^\sigma(\theta,0)=0$. The charts vary with the phase along the periodic solution. This describes a local branch, not every later return of a globally continued manifold to the same neighborhood.

## Depends on

- [Fixed-phase and whole-orbit exponential tracking sets](exponential-tracking-at-a-fixed-phase.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Hyperbolic linear map](../is-hyperbolic-linear.md)
- [Complex eigenvalues of a real linear map](../complex-eigenvalues.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Linear Solution Operator](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/linear-solution-operator.md)

## Proof depends on

- [Differentiability in the initial point](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-fderiv-at-solutions-initial.md): the first variational equation along $q$ is the derivative of the flow in its initial value. Subtracting $q(t)$ from the state leaves a periodic nonlinear remainder that vanishes to first order at zero.
- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): the linear solution operator transports the stable and unstable directions from one phase to the next. After the Floquet change of variables, the fixed-point graph construction is applied to a periodic nonlinear term, whose time estimates need only be uniform over one period.

## Expansion

Attach the Floquet reduction of Corollary 3.18 and the periodic-time version of the stable graph construction from §9.2 used in Theorem 12.8.

## Related topics

- [A smooth stable graph from forward orbits alone](../a-smooth-stable-graph-from-forward-orbits.md): the graph there is for iterates of a map near a fixed point; it does not establish phase-dependent fibers of an autonomous periodic orbit.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=331), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.3, Theorem 12.8, pp. 319–320, (12.13)–(12.20); §12.1, pp. 316–317, (12.5)–(12.8) for the time-period map and its flow direction.

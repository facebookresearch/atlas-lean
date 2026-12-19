# Backward-cone uniqueness with a stationary wall

Let $D\subseteq\mathbb R^n$ be a spatial domain with smooth boundary and let $c>0$. Fix a center $y\in\mathbb R^n$ and a time $\tau>0$. Consider the part of the backward wave cone inside the domain:

$$0<t<\tau,\qquad x\in D,\qquad \|x-y\|<c(\tau-t).$$

Let $u$ be a real classical solution of $u_{tt}-c^2\Delta_xu=0$ there, extending to a twice continuously differentiable function on an open neighborhood of the closure of the clipped cone. Suppose $u=u_t=0$ at $t=0$ for $x\in D$ with $\|x-y\|<c\tau$. At each point of the stationary wall $x\in\partial D$ inside the positive-time cone, assume either $u=0$ or $\partial_{n_D}u=0$, where $n_D$ is the spatial outward unit normal. Then $u=0$ throughout the displayed region. The wall condition is homogeneous; no condition on the solution is imposed on the sloping cone face.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): use the Euclidean metric in the spatial variables.
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Zero wave-energy flux through a stationary wall](zero-wave-energy-flux-through-a-stationary-wall.md): use the vanishing wall term in the time-truncated energy balance.

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Sign of the normalized wave flux form](sign-of-the-normalized-wave-flux-form.md): the sloping cone has an outgoing characteristic normal; only use the normalized form there, not on the stationary wall.
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md)
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): the only spatial-wall flux term involves $u_t\,\nabla_xu\cdot n_D$. If the normal derivative is nonzero, it remains nonzero locally, so the identically zero displacement trace on that wall neighborhood gives $u_t=0$.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Zero derivative within a closed interval gives a constant function](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): the cap energy gives $u_t=0$ at every interior point by continuity. For any $(t,x)$ in the clipped cone, $(s,x)$ stays in it for $0<s\le t$, since $D$ is stationary and $c(\tau-s)\ge c(\tau-t)$. Thus $u(t,x)=u(0,x)=0$, without assuming that $D$ intersected with a ball is connected.

## Expansion

Complete the balance on the region below each horizontal cut $0<T<\tau$. Justify the divergence theorem at the intersections of the faces, or pass to the limit from regular cuts. Use the zero bottom data, the outgoing sign on the cone and the wall argument restricted to times below $T$. Deduce that the energy on the cap is zero and use continuity there before integrating along each vertical segment.

## Related topics

- [Finite speed of propagation and domain of dependence for the wave equation](../finite-speed-of-propagation-for-wave-equation.md): the whole-space backward cone has no spatial wall contribution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=302), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 19 December 2026), §9.2.4, Theorem 9.2.4 and its wall-flux proof, p. 292; time-slice argument in §9.2.3, p. 291, and local energy identity (9.2.2), p. 289.

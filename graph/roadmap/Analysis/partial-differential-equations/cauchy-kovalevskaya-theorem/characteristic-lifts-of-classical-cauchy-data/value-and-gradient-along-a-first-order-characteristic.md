# Value and gradient along a first-order characteristic

Let $u$ be a real $C^2$ function on an open set in $\mathbb R^n$, and suppose $F(x,u(x),\nabla u(x))=0$ for $F(x,v,p)$ of class $C^1$ near this graph. Parameterize a spatial curve $x(t)$ by $\dot x=F_p(x,u(x),\nabla u(x))$. Writing $v(t)=u(x(t))$ and $p(t)=\nabla u(x(t))$, its lift satisfies

$$\dot x=F_p,\qquad \dot p=-F_x-F_v p,\qquad \dot v=p\cdot F_p,$$

with all partial derivatives of $F$ evaluated at $(x(t),v(t),p(t))$. If $F$ is independent of the value variable $v$, the first two equations close on $(x,p)$ as Hamilton’s equations with Hamiltonian $F(x,p)$; the last equation recovers the value from its initial value. The parameter $t$ labels points on a curve and need not be a coordinate of the original PDE.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Hamiltonian Vector Field](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/hamiltonian-vector-field.md): in this coordinate convention the position coordinates are $x$ and the momenta are $p$; the value-independent system has these Hamiltonian signs.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): apply the chain rule to $u\circ x$ and $(\partial_j u)\circ x$ along the characteristic curve, and to $x\mapsto F(x,u(x),\nabla u(x))$. The latter derivative is zero because the composite vanishes on the open set.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): differentiate $F(x,u(x),\nabla u(x))=0$ in direction $e_j$. The Hessian term is $\sum_k F_{p_k}\partial_j\partial_k u$; symmetry makes it $\dot p_j$, leaving $-F_{x_j}-F_vp_j$.

## Related topics

- [Geometric Hamilton–Jacobi theorem](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/variational-mechanics-and-noether-theory/hamilton-jacobi-equation-and-lagrangian-submanifolds.md): for $S_t+H(q,t,\nabla_q S)=0$ the spatial gradient graph lifts to Hamilton’s equations. That Hamiltonian does not depend on the value of $S$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=53), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.2.2, equation (2.2.2), p. 42; (2.2.5)–(2.2.9), pp. 42–43; Remark 2.2.3 and (2.2.10)–(2.2.12), p. 44.
- Pinned Mathlib: [chain rule for a Fréchet derivative along a differentiable curve](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Comp.lean#L375-L379) and [chain rule for composed Fréchet derivatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Comp.lean#L103-L107). These are calculus inputs only.

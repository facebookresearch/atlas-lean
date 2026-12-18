# Gradient pairing and volume in Euclidean chart coordinates

Let $x=\Phi(q)$ be a smooth coordinate diffeomorphism between open sets of $\mathbb R^n$, $n\ge1$. Write $J=D\Phi$, $g_{jk}=\partial_j\Phi\cdot\partial_k\Phi$, $(g^{jk})=(g_{jk})^{-1}$ and $w=\sqrt{\det(g_{jk})}$. For differentiable real fields $u,v$ let $U=u\circ\Phi$, $V=v\circ\Phi$. The Euclidean gradient pairing and volume element have the coordinate expressions

$$(\nabla u\cdot\nabla v)\circ\Phi=\sum_{j,k=1}^n g^{jk}\,\partial_j U\,\partial_k V,\qquad dx=w\,dq.$$

The inverse matrix occurs in the gradient pairing; the determinant in the volume factor is that of the metric itself.

## Depends on

- [Partial derivative on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Coordinate expression of a Riemannian metric](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): in column-vector notation $\nabla_q U=J^T(\nabla_x u)\circ\Phi$, and likewise for $V$. Contract using $g=J^TJ$.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the volume Jacobian is $|\det J|$. Since $\det(J^TJ)=(\det J)^2$, this is $w$, regardless of orientation.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=233), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.3, length element and dual metric (6.3.5)″–(6.3.6)″ and the volume element just before (6.3.9), p. 223; transformation of gradient components in §6.3.1, p. 220.

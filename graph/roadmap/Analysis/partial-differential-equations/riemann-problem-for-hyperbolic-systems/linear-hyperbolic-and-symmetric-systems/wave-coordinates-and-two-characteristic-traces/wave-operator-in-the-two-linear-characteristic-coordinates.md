# Wave operator in the two linear characteristic coordinates

Fix a speed $c>0$ and let $u$ be a real $C^2$ field on an open subset of the $(x,t)$ plane. Write $\xi=x+ct$, $\eta=x-ct$, and let $W(\xi,\eta)=u((\xi+\eta)/2,(\xi-\eta)/(2c))$ on the image of that subset. Then

$$u_{tt}(x,t)-c^2u_{xx}(x,t)=-4c^2W_{\xi\eta}(x+ct,x-ct).$$

Thus the homogeneous wave equation is the vanishing of the mixed derivative in these coordinates. The minus sign corresponds to using $x-ct$, not $ct-x$, as the second coordinate.

## Depends on

- [Partial derivative on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the inverse linear map gives $\partial_\xi=(\partial_x+c^{-1}\partial_t)/2$ and $\partial_\eta=(\partial_x-c^{-1}\partial_t)/2$. Apply the chain rule a second time to their composition.
- [Symmetry of the Hessian](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-symmetric.md): the two space-time cross terms cancel because the mixed partials agree at each interior point. For the global Hessian formulation, localize the twice differentiable field by a smooth cutoff equal to one near that point.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=63), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.4.1, Proposition 2.4.1, (2.4.1)–(2.4.2), p. 53, and the transformed equation (2.4.3), p. 54.

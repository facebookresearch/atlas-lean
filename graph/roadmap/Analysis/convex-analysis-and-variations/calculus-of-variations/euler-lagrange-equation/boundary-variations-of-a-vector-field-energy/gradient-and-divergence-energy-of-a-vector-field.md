# Gradient and divergence energy of a vector field

On a smooth bounded domain $\Omega\subset\mathbb R^n$, let $u:\overline\Omega\to\mathbb R^n$ be smooth and let $\alpha,\beta$ be real constants. The quadratic vector-field functional considered here is

$$\Phi[u]=\tfrac12\int_\Omega\biggl(\alpha\sum_{j,k=1}^n(\partial_j u_k)^2+\beta\Bigl(\sum_{j=1}^n\partial_j u_j\Bigr)^2\biggr)\,dx.$$

The first sum is the squared norm of the full Jacobian, not just its symmetric part; the second term squares the divergence. A stationary field has zero first variation $\left.\frac{d}{ds}\right|_{s=0}\Phi[u+s\eta]$ for each admissible smooth direction $\eta$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Has Smooth Boundary](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md): the boundary locally has a smooth defining function with nonvanishing differential.
- [Jacobian matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Partial derivative on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Divergence of a vector field](../../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=322), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.2, Example 10.4.2(a), (10.4.12), p. 312; §10.3.1–2, Definitions 10.3.1–2 and smoothness convention, p. 307.

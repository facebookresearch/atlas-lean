# Local conservation of energy for the classical wave equation

Let $u$ be a real $C^2$ function on an open region in space and time satisfying $u_{tt}=c^2\Delta_xu$ for a constant wave speed $c>0$. With $e=\tfrac12(u_t^2+c^2|\nabla_xu|^2)$ and $J=-c^2u_t\nabla_xu$, energy obeys the pointwise conservation law

$$
\partial_t e+\operatorname{div}_x J=0.
$$

## Depends on

- [Energy density and flux of a classical scalar wave](energy-density-and-flux-of-a-classical-wave.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Divergence of a vector field](../../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): take the Euclidean spatial Laplacian $\Delta_x=\sum_j\partial_{x_j}^2$.

## Proof depends on

- [Product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Strict derivative of the squared norm](../../../../hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*, §2.7.1](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=98), APM346, University of Toronto, PDF snapshot identified in the preface as 7 June 2021, (2.7.1)–(2.7.4), printed pp. 87–88; see also [§9.2.1](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=299), (9.2.1)–(9.2.2), p. 289.

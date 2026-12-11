# Orthogonal gradients of the components of a holomorphic map

Let $f=u+iv$ be holomorphic on an open subset of $\mathbb C$, where $u$ and $v$ are its real and imaginary parts. In the Euclidean coordinates $z=x+iy$, their gradients are perpendicular at each point:

$$
\langle\nabla u,\nabla v\rangle_{\mathbb R}=u_xv_x+u_yv_y=0.
$$

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): use the complex scalar field for complex derivatives and the real field for derivatives of parametrized curves.
- [Dot product on the plane](../../../../../Biology/epidemiology/stochastic-epidemic-models/diffusion-approximation-of-the-stochastic-sir-ep/dot.md): the coordinate formula for the dot product; here the norm is its Euclidean norm.
- [Tri Hex Plane Coordinates](../../../../../StatisticalMechanics/random-cluster-model/infinite-volume-random-cluster-measures/tri-hex/plane-positions-of-the-triangular-and-hexagonal/tri-hex-plane-coordinates.md): identify a complex number with its real and imaginary coordinates.
- [Gradient of a function on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): the components of the gradient are the real coordinate partial derivatives.

## Proof depends on

- [Vanishing of the Wirtinger derivative at points of complex differentiability](../../../several-complex-variables/hartogs-extension-theorem/bar-deriv-eq-zero-of-differentiable-at.md): the Wirtinger derivative with respect to the conjugate coordinate vanishes.
- [The Wirtinger derivative with respect to z̄](../../../several-complex-variables/hartogs-extension-theorem/bar-deriv.md): in real components this gives $u_x=v_y$ and $u_y=-v_x$.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=12), MAT 205A, revision of May 14, 2020, §3.2, displayed gradient calculation immediately after Lemma 2 and Exercise 3, printed p. 9; the Cauchy–Riemann equations are on pp. 7–8.

## Related topics

- [Complex velocity potential for steady two-dimensional irrotational incompressible flow](../../../../../Physics/fluid-mechanics/rotational-fluid-motion/complex-velocity-potential-for-planar-irrotational-flow.md): orthogonality of regular potential and stream-function level curves in a planar flow.

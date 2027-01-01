# Spatial integration by parts in the heat cutoff term

Let $u$ be a smooth real solution of $\partial_s u=\Delta_y u$ on $U_T=U\times(0,T]$, with $U\subseteq\mathbb R^n$ open and $T>0$. Fix [backward cylinders $Q_\rho$ and a cutoff $\eta$](cutoffs-on-backward-heat-cylinders.md) with $Q_r\subseteq U_T$. For $(x,t)\in Q_{r/2}$ set

$$
D_t=\{(y,s)\in Q_r:s<t\},\qquad G(y,s)=\Phi(t-s,x-y),
$$

where $\Phi$ is the heat kernel of diffusivity one, time argument first. The mixed term in the [cutoff forcing](duhamel-formula-for-a-cutoff-heat-solution.md) satisfies

$$
-2\int_{D_t}G\,\nabla_y u\cdot\nabla_y\eta\,dy\,ds
=2\int_{D_t}u\,\sum_{j=1}^n\partial_{y_j}\!\left(G\,\partial_{y_j}\eta\right)\,dy\,ds.
$$

The sum on the right is $\nabla_y G\cdot\nabla_y\eta+G\Delta_y\eta$. Here $\nabla_y G$ differentiates the map $y\mapsto\Phi(t-s,x-y)$ with $x,t,s$ fixed.

## Depends on

- [Cutoffs on backward heat cylinders](cutoffs-on-backward-heat-cylinders.md)
- [Duhamel formula for a heat solution multiplied by a cutoff](duhamel-formula-for-a-cutoff-heat-solution.md): the mixed term of $f$.
- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative](../../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Gradient of a scalar function](../../../../real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Moving a line derivative across a bilinear pairing](../../../../calculus-in-normed-spaces/integration-by-parts-for-directional-derivatives/moving-a-line-derivative-across-a-bilinear-pairi.md)
- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [A power is bounded by a multiple of an exponential](../../../../inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/exists-nat-pow-le-mul-exp.md)
- [Continuity and compact support give integrability](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-of-compactly-supported-continuous/continuity-and-compact-support-give-integrabilit.md)
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), [*Parabolic Partial Differential Equations*](https://home.mathematik.uni-freiburg.de/schikorra/PDEIIWS16/pde2.pdf#page=23), 23 June 2017, §1.6, proof of Theorem 1.6.1, p. 23 (the mixed gradient term in the integral for $v$ and the transfer of the spatial derivative, written here with the derivative on the full product).

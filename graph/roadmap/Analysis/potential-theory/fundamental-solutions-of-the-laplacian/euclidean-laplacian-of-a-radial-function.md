# Euclidean Laplacian in terms of the radial profile

Let $n\ge 1$ and $F:(0,\infty)\to\mathbb R$ be of class $C^2$. Define $u(x)=F(|x|)$ for nonzero $x\in\mathbb R^n$. At radius $r=|x|$, the sum of the second coordinate derivatives of $u$ is

$$
\Delta u(x)=F''(r)+\frac{n-1}{r}F'(r).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Radial functions on $\mathbb{R}^n$](../../function-spaces/radial-sobolev-embedding/is-radial.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Second coordinate derivative of a radial function](second-coordinate-derivative-of-a-radial-function.md)
- [Composition of continuously differentiable maps on sets](../../calculus-in-normed-spaces/smooth-maps/composition-on-sets.md): the smooth norm on the punctured space and the $C^2$ profile on the positive axis.
- [The derivative criterion for one more order on an open set](../../calculus-in-normed-spaces/smooth-maps/derivative-criterion-on-an-open-set.md): $Du$ is $C^1$, hence differentiable, on the punctured space.
- [The Laplacian on a vector space is the flat Laplacian at twice-differentiable points](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space-eq-laplacian.md): the flat Laplacian in the orthonormal basis of coordinate vectors.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025 (PDF of 5 October 2025), [§4.4, printed p. 107](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=110) (sum over coordinate directions) and [§6.3, Remark 6.15, printed p. 175](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=178) (the formula for a general radial function).
- Mathlib, [`contDiffAt_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Calculus.lean#L155-L157): smoothness of the norm away from zero.
- Mathlib, [`InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Laplacian.lean#L171-L175): the flat Laplacian as the trace of the second derivative in any orthonormal basis. The coordinate vectors are [`EuclideanSpace.basisFun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L787-L792).

## Related topics

- [Radial Laplacian](../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/stochastic-free-boundary-tumour-control-model/radial-laplacian.md): the three-dimensional expression used in a radial interval model.

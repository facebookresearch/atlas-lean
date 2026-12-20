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

- [Derivative of the norm in a real space applied to a vector](../../hilbert-spaces/derivatives-of-the-norm/fderiv-norm-apply-real.md)
- [The chain rule for gradients](../../real-functions/multivariable-calculus/gradient/gradient-comp.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Expansion

Attach the product and quotient rules used to differentiate the first coordinate derivative in Kinnunen’s §4.4 calculation on p. 107.

## Sources

- Juha Kinnunen, [*Partial Differential Equations*](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=110), Aalto University, 2025, §4.4, printed p. 107 (coordinate calculation for $x\ne 0$); [§6.3, Remark 6.15](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=178), printed p. 175 (the radial Laplacian formula).

## Related topics

- [Radial Laplacian](../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/stochastic-free-boundary-tumour-control-model/radial-laplacian.md): the three-dimensional expression used in a radial interval model.

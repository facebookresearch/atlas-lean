# Euclidean Laplacian in terms of the radial profile

Let $n\ge1$ and let $u(x)=F(|x|)$ be a real-valued radial function in $\mathbb R^n$. At a point $x\ne0$, write $r=|x|$ and suppose the profile $F$ is twice differentiable at $r$. With $\Delta$ the sum of the coordinate second derivatives,

$$
\Delta u(x)
 =\frac{1}{r^{n-1}}\left.\frac{d}{ds}\big(s^{n-1}F'(s)\big)\right|_{s=r}
 =F''(r)+\frac{n-1}{r}F'(r).
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Radial functions on $\mathbb{R}^n$](../../function-spaces/radial-sobolev-embedding/is-radial.md)
- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Derivative of the norm in a real space applied to a vector](../../hilbert-spaces/derivatives-of-the-norm/fderiv-norm-apply-real.md)
- [The chain rule for gradients](../../real-functions/multivariable-calculus/gradient/gradient-comp.md)
- [Divergence of the outward radial unit field](divergence-of-the-outward-radial-unit-field.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Derivatives and integrals of power laws](../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)

## Expansion

Attach the divergence product rule for a scalar profile times the radial unit field in Driver’s direct proof of (43.3), p. 898.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf), UC San Diego lecture notes, June 9, 2003, Chapter 43, Proposition 43.2, equation (43.3), printed p. 897 and proof on p. 898.

## Related topics

- [Radial Laplacian](../../../Biology/cancer-genomics/adaptive-therapy-and-tumour-control/stochastic-free-boundary-tumour-control-model/radial-laplacian.md): its three-dimensional expression on a radial interval.

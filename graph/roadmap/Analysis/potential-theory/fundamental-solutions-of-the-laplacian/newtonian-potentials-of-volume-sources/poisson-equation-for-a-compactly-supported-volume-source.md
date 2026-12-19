# Poisson equation for a compactly supported volume source

Let $n\ge 2$, let $v_n$ denote the volume of the unit ball in $\mathbb R^n$, and let $f:\mathbb R^n\to\mathbb R$ be smooth with compact support. Use the kernel

$$
\Phi(z)=\begin{cases}
-\log |z|/(2\pi), & n=2,\\
|z|^{2-n}/[n(n-2)v_n], & n\ge 3
\end{cases}
\qquad (z\ne 0).
$$

The function $u(x)=\int_{\mathbb R^n}\Phi(x-y)f(y)\,dy$ is twice continuously differentiable on $\mathbb R^n$. With $\Delta$ the sum of the second coordinate derivatives, one has, for every $x\in\mathbb R^n$,

$$
\Delta u(x)=\int_{\mathbb R^n}\Phi(y)\,(\Delta f)(x-y)\,dy=-f(x).
$$

## Depends on

- [Free-space fundamental solution of the negative Laplacian](../../green-s-identities-and-green-s-functions/free-space-fundamental-solution.md): fixes the normalization of the free-space kernel.
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Volume of the unit ball](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): here with the Euclidean metric.

## Proof depends on

- [Testing the free-space fundamental solution against a Laplacian](../../green-s-identities-and-green-s-functions/fundamental-solution-tested-against-a-laplacian.md): test the kernel against the translate and reflection of the smooth source.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for the difference quotients of the source.
- [Local integrability of the Newtonian and logarithmic kernels](local-integrability-of-the-newtonian-and-logarithmic-kernels.md): for the integral over the small ball.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for the normal derivative estimate.
- [The logarithm of the norm is harmonic on the punctured plane](../harmonic-on-nhd-log-norm-euclidean-space.md)
- [The Newtonian kernel is harmonic away from the origin](../harmonic-on-nhd-one-div-norm-pow-sub-two.md)
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): for the volume integral with $y\mapsto x-y$.
- [Coordinate derivatives of the free-space volume potential](coordinate-derivatives-of-the-free-space-volume-potential.md): moves the first and second coordinate derivatives onto the smooth source.

## Expansion


The coordinate derivative formulas give the integral for $\Delta u$ by summing the diagonal second derivatives. To obtain $-f(x)$, apply the kernel-testing identity to the compactly supported smooth function $y\mapsto f(x-y)$, whose Laplacian in $y$ is $(\Delta f)(x-y)$ (Kinnunen, Theorem 4.19, Steps 2, 4, and 7, pp. 111, 113, and 116).

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§4.4, Definition 4.16](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=111), p. 108 (normalization); [§4.5, Theorem 4.19](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=112), pp. 109–110 (source, regularity and equation), and proof, Steps 1–7, pp. 110–116 (the integral for $\Delta u$ is in Step 2, p. 111).

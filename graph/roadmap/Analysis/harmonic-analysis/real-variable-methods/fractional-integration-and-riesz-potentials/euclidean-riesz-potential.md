# Euclidean Riesz potential

For $0<\alpha<n$, the Riesz potential of a real function $f$ on $\mathbb R^n$ is the integral against the scalar kernel of order $\alpha$:

$$
I_\alpha f(x)=\int_{\mathbb R^n}\frac{f(y)}{|x-y|^{n-\alpha}}\,dy.
$$

The measure is Lebesgue measure and no normalizing coefficient multiplies the integral. For nonnegative measurable $f$ the value is in $[0,\infty]$; for signed $f$ the formula gives a finite value wherever the integral is absolutely convergent. The kernel may be set to zero at $y=x$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md): the kernel uses Euclidean distance.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): the kernel is integrated against ordinary Lebesgue volume in $\mathbb R^n$.
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): nonnegative data give an extended integral.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): for absolutely integrable signed data take the usual real integral.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.2, “Representation formulas and Riesz potentials”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=130), Department of Mathematics, Aalto University, 2026, Remark 5.12, printed p. 127, formula defining the Riesz potential.

## Related topics

- [Riesz Kernel](../../../../MeasureTheory/geometric-measure-theory/riesz-transforms-and-uniform-rectifiability/riesz-kernel.md): the vector-valued Riesz-transform kernel is not this scalar fractional integral.
- [The Newton potential is harmonic away from the origin](../../../potential-theory/fundamental-solutions-of-the-laplacian/newton-potential-harmonic.md): in dimension three the Newton kernel there is a signed constant multiple of the order-two scalar kernel here.

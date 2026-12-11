# Pointwise recovery from the gradient

Let $n\ge2$ and let $u:\mathbb R^n\to\mathbb R$ be continuously differentiable and zero outside a compact set. Write $\nabla u$ for its classical gradient and $\omega_{n-1}$ for the surface area of the Euclidean unit sphere $S^{n-1}$, so $\omega_{n-1}=n|B(0,1)|$ with Lebesgue volume on the right. At every $x\in\mathbb R^n$,

$$
u(x)=\frac{1}{\omega_{n-1}}\int_{\mathbb R^n}
 \frac{\nabla u(y)\cdot(x-y)}{|x-y|^n}\,dy .
$$

Here the dot denotes the Euclidean scalar product. For the unnormalized order-one Riesz potential $I_1 h(x)=\int_{\mathbb R^n} h(y)|x-y|^{1-n}\,dy$ of a nonnegative function $h$, the resulting pointwise estimate is

$$
|u(x)|\le \frac{1}{\omega_{n-1}}I_1(|\nabla u|)(x).
$$

The signed integral is absolutely convergent and the positive integral is finite. The value of either integrand at $y=x$ can be set to zero without changing the integral.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Hadamard's lemma](../../real-functions/multivariable-calculus/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md): fix $x$ and a unit vector $e$. Take $R$ so large that the support of $u$ lies inside $B(x,R)$. The fundamental theorem on the segment from $x$ to $x+Re$ gives $u(x)=-\int_0^\infty\nabla u(x+te)\cdot e\,dt$, since $u$ and its gradient vanish past $R$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): integrate over unit directions with ordinary surface measure $dS(e)$; the left side becomes $\omega_{n-1}u(x)$. The ray integrand is bounded and vanishes for $t\ge R$, so the radial and angular integrals may be interchanged.
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): substitute $y=x+te$ with $dy=t^{n-1}\,dt\,dS(e)$. Then $-e=(x-y)/|x-y|$ and $t^{1-n}=|x-y|^{1-n}$, giving the displayed signed kernel. Its magnitude near $x$ is bounded by $\|\nabla u\|_\infty |x-y|^{1-n}$; the radial Jacobian cancels this singular power, leaving a finite integral on a bounded radius interval.
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): take the absolute value of the integral and bound it by the integral of the absolute value.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): $|\nabla u(y)\cdot(x-y)|\le |\nabla u(y)|\,|x-y|$ leaves the order-one potential with the same sphere-area factor.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.2, Lemma 5.11 and its ray-integration proof, pp. 126–127](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=129); [Remark 5.12, p. 127](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=130).

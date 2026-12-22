# Pointwise recovery from the gradient

Let $n\ge1$ and let $u:\mathbb R^n\to\mathbb R$ be continuously differentiable and zero outside a compact set. Write $\nabla u$ for its classical gradient and $\omega_{n-1}$ for the surface area of the Euclidean unit sphere $S^{n-1}$, so $\omega_{n-1}=n|B(0,1)|$ where $B(0,1)=\{y\in\mathbb R^n:|y|<1\}$ uses the Euclidean norm and the bars denote Lebesgue volume. At every $x\in\mathbb R^n$,

$$
u(x)=\frac{1}{\omega_{n-1}}\int_{\mathbb R^n}
 \frac{\nabla u(y)\cdot(x-y)}{|x-y|^n}\,dy .
$$

For $n=1$, the unit sphere consists of two directions, $\omega_0=2$, and the scalar kernel away from $y=x$ is the sign of $x-y$.

Here the dot denotes the Euclidean scalar product. If $n\ge2$, then for the unnormalized order-one Riesz potential $I_1 h(x)=\int_{\mathbb R^n} h(y)|x-y|^{1-n}\,dy$ of a nonnegative function $h$, the resulting pointwise estimate is

$$
|u(x)|\le \frac{1}{\omega_{n-1}}I_1(|\nabla u|)(x).
$$

The signed integral is absolutely convergent; in the range $n\ge2$ of the potential estimate, the positive integral is finite as well. The value of either integrand at $y=x$ can be set to zero without changing the integral.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [Gradient of a function on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md): the gradient is the vector of first partial derivatives.
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): take order one on the whole of Euclidean space.
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md): $u$ is zero outside such a set.
- [Surface measure on the boundary](../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): use ordinary surface area on the boundary of the unit ball, not a measure of total mass one.
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Directional derivative from the gradient](../../real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md): apply the line-derivative formula at $x+te$ in the direction $e$. The derivative of $t\mapsto u(x+te)$ is $\nabla u(x+te)\cdot e$.
- [Hadamard's lemma](../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md): fix $x$ and a unit vector $e$. Take $R$ so large that the support of $u$ lies inside $B(x,R)$. The fundamental theorem on the segment from $x$ to $x+Re$ gives $u(x)=-\int_0^\infty\nabla u(x+te)\cdot e\,dt$, since $u$ and its gradient vanish past $R$.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): integrate over unit directions with ordinary surface measure $dS(e)$; the left side becomes $\omega_{n-1}u(x)$. The ray integrand is bounded and vanishes for $t\ge R$, so the radial and angular integrals may be interchanged.
- [Change of variables on an injective differentiable image](../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): translation from the radial displacement to the integration variable.
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): take the absolute value of the integral and bound it by the integral of the absolute value.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): $|\nabla u(y)\cdot(x-y)|\le |\nabla u(y)|\,|x-y|$ leaves the order-one potential with the same sphere-area factor.

## Expansion

Attach the Euclidean polar integration theorem with angular measure of total mass $n|B(0,1)|$ used in the ray argument of Kinnunen, Lemma 5.11, pp. 126–127.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.2, (5.9)–(5.10) and the ensuing one-dimensional identity, Lemma 5.11 and its ray-integration proof, pp. 126–127](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=129); [Remark 5.12, p. 127](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=130).
- Pinned Mathlib supplies the [polar product-measure change of variables on the punctured space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L140-L145) and the [total mass of its angular measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/HaarToSphere.lean#L88-L94). With Lebesgue volume, that mass is $n|B(0,1)|$. These are proof inputs, not an implementation of the signed representation.

# Ball mean oscillation bounded by the gradient potential

Let $n\ge2$ and $B=B(x,r)\subset\mathbb R^n$ be an open ball of radius $r>0$. Write $u_B=|B|^{-1}\int_Bu(y)\,dy$. If $u:\mathbb R^n\to\mathbb R$ is $C^1$, then for **every** $z\in B$,

$$
|u(z)-u_B|\le C(n)\int_B\frac{|\nabla u(y)|}{|z-y|^{n-1}}\,dy.
$$

For $u\in W^{1,1}_{\mathrm{loc}}(\mathbb R^n)$ the same estimate holds for Lebesgue-almost every $z$ in the fixed ball, with the weak gradient. Here $u$ and its first weak derivatives need only be locally integrable. The integral uses the Euclidean length of the gradient on $B$ itself; its value does not depend on the integrand at $y=z$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Spatial mean](../../sobolev-classes-on-space-time-cylinders/spatial-mean.md)
- [Partial derivative](../partial-deriv.md)
- [Weak derivative](../is-weak-deriv.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Hadamard's lemma](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md): express the value difference as the integral of the derivative along the segment, which stays inside the ball.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): bound the directional derivative by the gradient length times the length of the segment.
- [Meyers–Serrin theorem (H = W)](../../sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): for the almost-everywhere clause approximate in first-order Sobolev norm on the fixed ball; convergence of the ball means and an almost-everywhere extraction for the function and its gradient potential pass the inequality to the limit.
- [Spherical-cap oscillation bound by the gradient potential](spherical-cap-oscillation-bound-by-the-gradient-potential.md)
- [Local order-one potential bound in L¹ on a ball](local-order-one-potential-bound-in-l1-on-a-ball.md)

## Expansion


The spherical-cap estimate controls the surface integral at each radius, and the local $L^1$ potential bound controls the error from replacing the weak gradient by smooth gradients. To finish the proof, integrate the cap estimate over radii up to $2r$ and divide by $|B|$. Apply the segment argument to smooth approximants on the fixed ball, then pass to the limit along a common almost-everywhere subsequence for the functions and their gradient potentials, using convergence of the ball means (Kinnunen, §5.3, Lemma 5.22 and Remark 5.23(1), pp. 133–135).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.3, Lemma 5.22, pp. 133–134](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=136) and [Remark 5.23(1), pp. 134–135, at exponent one](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=137).

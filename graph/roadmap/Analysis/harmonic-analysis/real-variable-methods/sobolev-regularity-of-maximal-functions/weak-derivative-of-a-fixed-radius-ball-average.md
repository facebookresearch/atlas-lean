# Weak derivative of a fixed-radius ball average

Let $n\ge 1$, $1<p<\infty$ and $u\in W^{1,p}(\mathbb R^n)$ be real-valued. For a fixed $r>0$ put

$$
A_r u(x)=\frac{1}{|B(x,r)|}\int_{B(x,r)} |u(y)|\,dy,
$$

where $B(x,r)$ is the open Euclidean ball and $|B(x,r)|$ is its Lebesgue measure. Then $A_r u\in W^{1,p}(\mathbb R^n)$. For each $j=1,\dots,n$, its weak partial derivative satisfies

$$
D_j(A_r u)(x)=\frac{1}{|B(x,r)|}\int_{B(x,r)}D_j(|u|)(y)\,dy
\qquad\text{for almost every }x\in\mathbb R^n.
$$

The integrand on the right is the signed weak derivative of the absolute value.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Weak gradients of the positive and negative parts](../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/weak-gradients-of-the-positive-and-negative-parts.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Weak gradients of the positive and negative parts](../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/weak-gradients-of-the-positive-and-negative-parts.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Invariance of the Bochner integral under $x \mapsto g - x$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Strong $L^p$ bound for centered maximal averages](../level-set-bounds-for-centered-maximal-averages/strong-lp-bound-for-centered-maximal-averages.md)

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=127), Department of Mathematics, Aalto University, 2026, §5.1, proof of Theorem 5.6, p. 124, the normalized indicator and the two convolution identities. The derivative identity is stated there as an exercise.

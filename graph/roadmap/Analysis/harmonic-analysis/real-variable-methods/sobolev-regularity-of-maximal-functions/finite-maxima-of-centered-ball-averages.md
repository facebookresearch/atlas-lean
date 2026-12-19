# Finite maxima of centered ball averages

Let $n\ge 1$, $1<p<\infty$ and $u\in W^{1,p}(\mathbb R^n)$ be real-valued. Let $(r_m)_{m\ge 1}$ enumerate the positive rational numbers. For $k\ge 1$ set

$$
v_k(x)=\max_{1\le m\le k}\frac{1}{|B(x,r_m)|}\int_{B(x,r_m)}|u(y)|\,dy,
$$

using open Euclidean balls and Lebesgue measure. Then $v_k\in W^{1,p}(\mathbb R^n)$, and $v_k(x)$ increases to the centered maximal function $Mu(x)$ at every $x$, allowing an infinite limit. For $j=1,\dots,n$ and each $k$,

$$
|D_j v_k(x)|\le M(D_j u)(x)\qquad\text{for almost every }x\in\mathbb R^n.
$$

Here $D_j$ is the weak partial derivative. The sequence $(v_k)$ is bounded in $W^{1,p}(\mathbb R^n)$.

## Depends on

- [Centered maximal function on Euclidean space](centered-maximal-function-on-euclidean-space.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Sobolev norm](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Weak derivative of a fixed-radius ball average](weak-derivative-of-a-fixed-radius-ball-average.md)
- [Weak gradients of the positive and negative parts](../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/weak-gradients-of-the-positive-and-negative-parts.md)
- [Weak gradients of minima and maxima](../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/weak-gradients-of-minima-and-maxima.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Strong $L^p$ bound for centered maximal averages](../level-set-bounds-for-centered-maximal-averages/strong-lp-bound-for-centered-maximal-averages.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md)

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=127), Department of Mathematics, Aalto University, 2026, §5.1, proof of Theorem 5.6, pp. 124–125, from the enumeration of radii to the uniform Sobolev bound. See also Theorem 2.3 and Remarks 2.4(1),(3), pp. 29–31, and Theorem 5.3(2), p. 122.

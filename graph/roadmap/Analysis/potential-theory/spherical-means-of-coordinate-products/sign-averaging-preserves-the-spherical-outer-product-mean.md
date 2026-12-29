# Sign averaging preserves the spherical outer-product mean

**Lemma.** Let $d\ge 2$ be an integer and let $\mu$ be the [surface measure](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md) on the Euclidean [unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md) $S^{d-1}$, normalized to total mass one. Let $\mathcal D_d$ consist of all diagonal $d\times d$ matrices with each diagonal entry equal to $1$ or $-1$. With $T$ denoting transpose and the [integrals](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) taken entry by entry,

$$
\int_{S^{d-1}} 2^{-d}\sum_{D\in\mathcal D_d}(Dx)(Dx)^T\,d\mu(x)
=\int_{S^{d-1}}xx^T\,d\mu(x).
$$

## Depends on

- [Unit sphere](../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Sources

- J. Cantarella, K. Chapman, P. Reiter and C. Shonkwiler, [*Open and closed random walks with fixed edgelengths in $\mathbb R^d$*](https://www.math.colostate.edu/~clayton/research/papers/closure.pdf#page=15), author version dated 4 June 2018, *Journal of Physics A* **51** (2018), 434002, §4.4, proof of Proposition 15, p. 15, the justification for averaging over the diagonal sign matrices.

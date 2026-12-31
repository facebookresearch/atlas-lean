# Operator K-theory and Hilbert-module constructions

Finite matrix corners and unitization define the relative groups of a
possibly nonunital C-star algebra. Tensor norms supply completed coefficient
algebras, while Busby homomorphisms describe extensions with fixed ideal and
quotient identifications. Graded interior tensor products and stabilization
provide Hilbert-module constructions used in operator K-theory.

## Constructions and results

- [Spatial and maximal C-star tensor products](cstar-tensor-products.md).
- [Reconstruction from a Busby homomorphism](busby-reconstruction.md).
- [Paths in the direct limit topology on stable invertible matrices](paths-in-the-direct-limit-of-invertible-matrices.md)
- [Stable idempotent classes](stable-idempotent-classes.md).
- [Block addition of stable idempotent classes](block-addition-of-stable-idempotent-classes.md).
- [The map on stable idempotent classes](map-on-stable-idempotent-classes.md).
- [The Grothendieck group of stable idempotent classes](idempotent-grothendieck-group.md).
- [Relative operator K0](relative-operator-k-zero.md).
- [The induced map on relative operator K0](map-on-relative-operator-k-zero.md).
- [Comparing stable idempotents and projections](comparison-of-stable-idempotents-and-projections.md).
- [Stable invertible matrices and finite-stage paths](stable-path-relation-on-invertible-matrices.md)
- [Stable path classes of invertible matrices form a commutative group](stable-components-of-invertible-matrices-form-a-commutative-group.md)
- [Invertible matrices over a C-star algebra deform to unitary matrices](unitary-picture-of-stable-invertible-matrices.md)
- [Stable invertible homotopy K1](stable-invertible-homotopy-k1.md).
- [Functoriality and homotopy invariance of operator K1](functoriality-and-homotopy-invariance-of-operator-k1.md)

## Kasparov stabilization

- [Absorption by the standard Hilbert module](kasparov-absorption.md).
- [Degree-zero absorption by the graded standard module](kasparov-graded-absorption.md).
- [Realization as the range of a graded projection](kasparov-graded-projection.md).

Countable generation concerns the summand $E$, not the standard module
$H_B$: the latter need not be countably generated when the coefficient
algebra $B$ is not $\sigma$-unital. This distinction matters in the
[unitization argument](../../../../../sources/functional-analysis-operator-k-foundations.md#stabilization-scope)
for absorption.

Work first over the forced unitization $B^+=\mathbb C\oplus B$, with
$E$ carrying its original norm. Choose a bounded generating sequence
$(\eta_j)_{j\in\mathbb N}$ for $E$ in which each term recurs infinitely
often. For the coordinate vectors $\xi_j$ of $H_{B^+}$, the compact
module operator to construct is

$$
T:H_{B^+}\longrightarrow E\oplus H_{B^+},\qquad
T\xi_j=(2^{-j}\eta_j,4^{-j}\xi_j).
$$

The two density checks are for the range of $T$ in the direct sum and
for the range of $T^*T$ in $H_{B^+}$. They allow the isometry
$(T^*T)^{1/2}\xi\mapsto T\xi$ to extend to a unitary without assuming a
polar decomposition for arbitrary Hilbert-module operators. To return
to $B$, restrict both directions to the closed spans of products with
the ideal $B$. These spans are $E$ in $E$ and $H_B$ in $H_{B^+}$,
using the coordinatewise inclusion in the second case. The dense-range
condition on the compact operator belongs to the construction over
$B^+$, not to the conclusion over $B$.

In the graded construction over $B^+$, the two copies of the standard
module have opposite gradings. Matching the even and odd parts of the
generators to the coordinate vectors in the first and second copies,
respectively, keeps the [rank-one terms of degree zero](../../graded-c-star-algebras/module/rank-one-is-homogeneous-operator.md).
For the graded unitary $U:E\oplus\widehat H_B\to\widehat H_B$ over $B$,
the restriction $Vx=U(x,0)$ identifies the summand $E$ with the range
of the projection $VV^*$.

## Unitization prerequisites

- [Coefficient inclusion into a unitization](unitization-coefficient-inclusion.md).
- [Map induced on unitizations](unitization-star-map.md).
- [Preservation of the coefficient norm](unitization-coefficient-norm.md).
- [Hilbert module over the unitized coefficient algebra](hilbert-module-unitization.md).

## Related results

- [Compact-parametrix theorem](../../../operator-theory/compact-and-fredholm/atkinson-compact-parametrix.md).

## Background

- [C-star foundations](../../cstar-foundations/README.md).
- [Calkin quotient](../../../operator-theory/compact-and-fredholm/calkin/calkin-algebra.md).
- [Exact C-star extensions](../../../not-yet-classified/basic/cstar-extension.md).
- [Completed interior tensor product](../../internal-tensor-products/completion/completed-tensor.md).
- [Completed tensor grading](../../graded-c-star-algebras/grading/completed-grading.md).
- [Completed standard Hilbert module](../../hilbert-c-star-modules/standard/standard.md).
- [Index homotopy](../../../operator-theory/compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/README.md).

## Further source work

Further source work concerns countable generation under general graded
interior tensor products. The [source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#graded-interior-tensor-scope)
records this separate boundary. The existing [base-change countability](../../hilbert-c-star-modules/generation/countably-generated-base-change.md)
and [two-factor product countability](../../hilbert-c-star-modules/generation/prod.md)
results concern special cases.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.
- Nigel Higson and John Roe, *Analytic K-Homology*.

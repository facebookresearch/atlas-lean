# The enveloping algebra of a vector-space direct sum of Lie subalgebras

Let $k$ be a [field](../../rings-and-fields/field.md) and $\mathfrak g$ a [Lie algebra](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md) over $k$, and let $\mathfrak g_1, \ldots, \mathfrak g_n$ be [Lie subalgebras](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-subalgebra.md) of $\mathfrak g$ such that the underlying vector space of $\mathfrak g$ is their [internal direct sum](../../graded-structures/internal-direct-sum-decompositions/statement.md) $\mathfrak g_1 \oplus \cdots \oplus \mathfrak g_n$; the brackets $[\mathfrak g_i, \mathfrak g_j]$ may be arbitrary. For each $i$ let $\iota_i\colon U(\mathfrak g_i) \to U(\mathfrak g)$ be the [algebra map](../../associative-algebras/functorial-enveloping-algebra-maps-and-the-scala/map.md) of [universal enveloping algebras](../universal-enveloping-algebra.md) induced by the inclusion $\mathfrak g_i \subseteq \mathfrak g$.

**Corollary.** For every ordering $\tau$ of $\{1, \ldots, n\}$, the linear map from the [tensor product](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md) $U(\mathfrak g_{\tau(1)}) \otimes \cdots \otimes U(\mathfrak g_{\tau(n)})$ over $k$ to $U(\mathfrak g)$ that sends $a_1 \otimes \cdots \otimes a_n$ to $\iota_{\tau(1)}(a_1) \cdots \iota_{\tau(n)}(a_n)$ is a linear isomorphism.

## Remarks

The source's claims beyond the statement above.

The corollary also holds for infinitely many subalgebras, the tensor product then being spanned by the tensors of elements almost all of which are $1$; for one-dimensional subalgebras it is the [basis form of the theorem](../../not-yet-classified/basis/ordered-basis.md), of which it is thus a generalisation.

## Depends on

- [Lie algebra](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-algebra.md)
- [Field](../../rings-and-fields/field.md)
- [Universal enveloping algebra of a Lie algebra](../universal-enveloping-algebra.md)
- [Lie subalgebra](../finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/lie-subalgebra.md)
- [The algebra map between enveloping algebras induced by a Lie algebra homomorphism](../../associative-algebras/functorial-enveloping-algebra-maps-and-the-scala/map.md)
- [Formal sums of bilinear generators](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md)
- [Internal direct sum decompositions — definition](../../graded-structures/internal-direct-sum-decompositions/statement.md)

## Proof depends on

- [Ordered Basis](../../not-yet-classified/basis/ordered-basis.md) (for an ordered basis made of bases of the $\mathfrak g_i$)
- [A product basis for the tensor product of free modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md) (the tensor products of ordered monomials of the factors)

## Expansion

A good expansion adds the Mathlib-credited page of `DirectSum.IsInternal.collectedBasis`, which states that bases of the summands of an internal direct sum together form a basis of the whole module, as the source's proof needs.

## Sources

- P. Etingof, *Lie groups and Lie algebras*, 2026.

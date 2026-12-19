# Every ordered field has a real closure

For any ordered field $(K,P)$, there exists a field extension $R/K$ that is algebraic and real closed and whose order agrees with $P$ on $K$. No assumption that $K$ is Archimedean is needed.

## Depends on

- [Real closure of a field with a specified order](definition.md)

## Proof depends on

- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md), for an ambient algebraic closure of the base.
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), for transitivity of algebraicity in a tower and the algebraic-closure facts in §2.
- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md), for inclusion of the ordered intermediate fields, respecting their orders.
- [Zorn's lemma](../../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md), for a maximal such ordered intermediate field.
- [Extending a prescribed order to a field extension](../order-extension-to-a-field.md), for the restriction condition on the cones along a chain.

## Expansion

Supply the compatible order on a union of a chain of ordered intermediate fields, the embedding of further algebraic extensions in an algebraic closure, and the maximality criterion for real closedness in Proposition 1.7.2.

## Related results

- [An ordered-field test for real closedness](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/ordered-field-test.md), for the ordered-field criterion used in Proposition 1.7.2.
- [When a prescribed field order extends after adjoining a square root](https://github.com/facebookresearch/atlas-lean/blob/7783b1d49f6ec5dc86599c9c7157dc8044e27b19/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/extending-orders-to-algebraic-fields/adjoining-a-square-root.md), a square-root step in the proof of Proposition 1.7.2.
- [Every field order extends across a finite extension of odd degree](https://github.com/facebookresearch/atlas-lean/blob/7783b1d49f6ec5dc86599c9c7157dc8044e27b19/graph/roadmap/Algebra/rings-and-fields/sums-of-squares-and-orderable-fields/extending-orders-to-algebraic-fields/extensions-of-odd-degree.md), for the odd-degree step in that proof.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Theorem 1.7.3, printed p. 28, with proof pp. 28–29; Proposition 1.7.2, p. 28, supplies the maximality criterion.

# Real closure of a field with a specified order

Let $K$ be a field with a specified field order, and let $P$ be its nonnegative cone. An extension field $R$ of $K$ is a **real closure of $(K,P)$** if it is algebraic over $K$, it is real closed, and its field order restricts to the specified order on $K$.

Algebraic means that each element of $R$ satisfies a nonzero polynomial over $K$. The order used on a real closed field has the squares as its nonnegative cone. Thus the restriction condition refers to the given $P$, not merely to the existence of some order on $K$.

## Depends on

- [Field](../../field.md)
- [Subfield](../../subfield.md), identifying the base with its image in the extension.
- [Field theory reading route](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), for algebraic field extensions and their description by polynomial equations.
- [Maximal proper preorderings of a field](../field-orders-from-maximal-preorderings.md), for the nonnegative cone of a field order.
- [Extending a prescribed order to a field extension](../order-extension-to-a-field.md), for restriction of an order to the prescribed order.

## Proof depends on

None beyond the statement prerequisites; this is a definition.

## Expansion

Supply the real-closed field predicate and its canonical square-cone order in the setting of Definition 1.7.1.

## Related results

- [Real closed field](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md)
- [Nonnegative elements are exactly the squares](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Definition 1.7.1, printed p. 28. Its order convention refers to §§1.3.1 and 1.4.3–1.4.5.

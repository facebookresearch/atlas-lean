# Two real closures of the same ordered field are uniquely isomorphic over the base

Let $R_1$ and $R_2$ be real closures of the same ordered field $(K,P)$. There is exactly one field isomorphism $R_1\to R_2$ over $K$: it identifies the two copies of each element of $K$.

The uniqueness here is among all field isomorphisms over $K$, not just isomorphisms separately required to respect the orders.

## Depends on

- [Real closure of a field with a specified order](definition.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), for the bijectivity required of a field isomorphism.

## Proof depends on

- [Extending an ordered field embedding to an algebraic ordered extension](extending-an-ordered-embedding.md), applied with each real closure in turn as target.

## Expansion

Supply the preservation of the square-cone orders by field isomorphisms and the two identity-composite comparisons from Theorem 1.7.5 used in the proof of Corollary 1.7.6.

## Related results

- [Nonnegative elements are exactly the squares](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md), for why a field isomorphism between real closed fields respects their orders.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Corollary 1.7.6, printed p. 29, with proof p. 30.

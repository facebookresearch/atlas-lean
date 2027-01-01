# Maximal proper preorderings of a field

Let $K$ be a field and $P\subseteq K$. A *proper preordering* of a field is a subset containing every square and closed under addition and multiplication, but not containing $-1$. A field order is a total order invariant under addition and preserved by multiplication by nonnegative elements. The following are equivalent:

1. $P$ is the set of nonnegative elements for a field order on $K$.
2. $P$ is a proper preordering and $P\cup(-P)=K$, where $-P=\{-x:x\in P\}$.
3. $P$ is maximal under inclusion among the proper preorderings of $K$.

## Depends on

- [Field](../field.md)
- [Proper preordering of a commutative ring](../../ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/proper-preordering.md)
- [Power set of a subset of a fixed set](../../../SetTheory/sets-functions-relations/power-set.md)
- [Partially ordered set](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

- [Field orders and their nonnegative cones](field-orders-and-their-nonnegative-cones.md)
- [Spanning and maximality for a proper preordering](spanning-and-maximality.md)
- [A proper preordering of a field has zero support](../../ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/pointed-over-a-field.md)
- [Sums of squares in an ordered semiring are nonnegative](nonnegative.md)
- The order axioms for the nonnegativity of squares and exclusion of $-1$ from a field order cone.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1 (2022), Definition 1.1.4 and Proposition 1.1.6, p. 2, Proposition 1.1.19 and its proof, pp. 6–7, Definition 1.2.1 and Example 1.2.2(b), p. 7, Proposition 1.2.7, p. 8, Lemma 1.2.8, pp. 8–9, and Theorem 1.2.9 with proof, p. 9.
- Christoph Schwarzweller, [*Formally Real Fields*](https://mizar.uwb.edu.pl/fm/2017-25/pdf25-4/realalg2.pdf), *Formalized Mathematics* 25 (2017), 249–259, §3, p. 252, Propositions (28) and (30) and the observation after (28), for maximality, positive cones, spanning and orderings when the field has a preordering.

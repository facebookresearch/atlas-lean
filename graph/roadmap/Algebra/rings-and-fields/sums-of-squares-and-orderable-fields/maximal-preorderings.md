# Maximal proper preorderings of a field

Let $K$ be a field and $P\subseteq K$. A *proper preordering* of a field is a subset containing every square and closed under addition and multiplication, but not containing $-1$. A field order is a total order invariant under addition and preserved by multiplication by nonnegative elements. The following are equivalent:

1. $P$ is the set of nonnegative elements for a field order on $K$.
2. $P$ is a proper preordering and $P\cup(-P)=K$, where $-P=\{-x:x\in P\}$.
3. $P$ is maximal under inclusion among the proper preorderings of $K$.

## Depends on

- [Proper preordering of a commutative ring](../../ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/proper-preordering.md)
- [Field](../field.md)
- [Power set of a subset of a fixed set](../../../SetTheory/sets-functions-relations/power-set.md)
- [Strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Partially ordered set](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Finite sums of squares](sum-of-squares.md)

## Proof depends on

- [A proper preordering of a field has zero support](../../ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/pointed-over-a-field.md)
- [Strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Sums of squares in an ordered semiring are nonnegative](nonnegative.md)

## Expansion

Theorem 1.2.9 uses the cone description of field orders, the intersection $P\cap(-P)$ for a proper preordering, and the enlargement $P+aP=\{s+at:s,t\in P\}$. See Proposition 1.1.19, Proposition 1.2.7 and Lemma 1.2.8 of the cited notes.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Proposition 1.1.19, pp. 6–7; Definition 1.2.1, p. 7; Theorem 1.2.9 and proof, p. 9.
- Christoph Schwarzweller, [*Formally Real Fields*](https://mizar.uwb.edu.pl/fm/2017-25/pdf25-4/realalg2.pdf), *Formalized Mathematics* 25 (2017), 249–259, §3, p. 252: Propositions (28) and (30) identify maximal preorderings with positive cones and field orderings; the observation immediately after (28) identifies maximality with spanning.

# Spanning and maximality for a proper preordering

Let $K$ be a field and let $P\subseteq K$ contain every square, be closed under addition and multiplication, and exclude $-1$. Then the following are equivalent:

1. $P$ is spanning: for each $a\in K$, at least one of $a$ and $-a$ belongs to $P$.
2. $P$ is maximal among proper preorderings of $K$: whenever $P\subseteq T\subseteq K$ and $T$ has the same square, closure and exclusion properties, one has $T=P$.

## Depends on

- [Field](../field.md)
- [Proper preordering of a commutative ring](../../ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/proper-preordering.md)
- [Power set of a subset of a fixed set](../../../SetTheory/sets-functions-relations/power-set.md)

## Proof depends on

- [Adjoining one element to a preordering](adjoining-an-element-to-a-preordering.md)
- [A proper preordering of a field has zero support](../../ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/pointed-over-a-field.md)
- The two enlargements $P+aP$ and $P+(-a)P$ from the adjunction lemma, and the simultaneous $-1$ membership calculation in the proof of Theorem 1.2.9.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1 (2022), Definition 1.2.1, p. 7, Proposition 1.2.7, p. 8, and Theorem 1.2.9(b)–(c), including the argument for spanning in the proof of (c) to (a), p. 9.
- Christoph Schwarzweller, [*Formally Real Fields*](https://mizar.uwb.edu.pl/fm/2017-25/pdf25-4/realalg2.pdf), *Formalized Mathematics* 25 (2017), 249–259, §3, Definition 1 on p. 251 and the observation following Proposition (28) on p. 252, for the equivalence of spanning and maximality in a preordered field.

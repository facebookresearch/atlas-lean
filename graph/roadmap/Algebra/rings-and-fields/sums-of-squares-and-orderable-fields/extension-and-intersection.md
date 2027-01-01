# A proper preordering of a field is the intersection of its extending order cones

Let $T$ be a proper preordering of a field $K$: it contains every square, is closed under sums and products, and excludes $-1$. There exists a field order in which every member of $T$ is nonnegative. Moreover, $T$ is the intersection of the nonnegative cones of all such orders. Thus the quantifier ranges only over orders extending $T$, and this family of orders is nonempty.

## Depends on

- [Proper preordering of a commutative ring](../../ordered-algebraic-structures/ordered-rings-and-fields/orderings-of-rings-and-their-support/proper-preordering.md)
- [Field](../field.md)
- [Strict total order](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/strict-total-orders/strict-total-order.md)
- [Power set of a subset of a fixed set](../../../SetTheory/sets-functions-relations/power-set.md)

## Proof depends on

- [Adjoining one element to a preordering](adjoining-an-element-to-a-preordering.md)
- [Zorn's lemma](../../../Order/ordered-sets/chains-directed-sets-and-maximality/zorns-lemma.md)
- [Maximal proper preorderings of a field](field-orders-from-maximal-preorderings.md)

## Expansion

- Prove that if $T$ is a preordering of a field $K$ and $a\in K$, then $T+aT=\{s+at: s,t\in T\}$ is again a preordering of $K$ (Schweighofer, 2022, Lemma 1.2.8, pp. 8–9).
- Prove that a preordering $T$ of a field $K$ is proper if and only if $T\cap(-T)=\{0\}$ (Schweighofer, 2022, Proposition 1.2.7, p. 8).
- Prove that the union of a nonempty chain, under inclusion, of proper preorderings of a field $K$ containing $T$ is again a proper preordering of $K$ containing $T$ (stated without proof in Schweighofer, 2022, proof of Theorem 1.2.10, p. 9).
- Prove that if $T$ is a proper preordering of a field $K$ and $a\in K\setminus T$, then the preordering $T-aT=\{s-at: s,t\in T\}$ is proper (Schweighofer, 2022, proof of Theorem 1.2.10, p. 9).

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Theorem 1.2.10 and proof, p. 9.
- Christoph Schwarzweller, [*Formally Real Fields*](https://mizar.uwb.edu.pl/fm/2017-25/pdf25-4/realalg2.pdf), *Formalized Mathematics* 25 (2017), 249–259, §3, p. 252: Proposition (31) extends a preordering of a preordered field to an ordering; Definition 2 and Propositions (32)–(33) give the intersection formula for a preordering of an ordered field.

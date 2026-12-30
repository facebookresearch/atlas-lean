# Bag equivalence is query isomorphism

Let $Q$ and $Q'$ be conjunctive queries without constants and without inequalities, in which every head variable occurs in the body, over a common relational schema and with heads of the same arity. They have equal answer multiplicities on every finite bag database at every output tuple if and only if a bijection of their variables takes the ordered head of $Q$ to that of $Q'$ and its body to that of $Q'$ as a multiset of atoms. This includes Boolean queries.

## Depends on

- [Bag equivalence of conjunctive queries](bag-equivalence-of-conjunctive-queries.md)
- [Isomorphism of conjunctive queries with repeated atoms](isomorphism-of-conjunctive-queries-with-repetitions.md)

## Proof depends on

- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)
- [Canon DB](conjunctive-queries-and-the-chandra-merlin-theor/canon-db.md), the canonical database of a query without constants
- [A polynomial has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Expansion

A good expansion starts by checking the statement against Theorem 5.2 of the source cited below, p. 65. It then separates the reindexing of valuations, which gives one direction, from the converse: freeze the variables, vary the weights of the distinct frozen facts independently, recover the monomial that records the full occurrence counts at the frozen head, and use both directions to obtain a bijection. The canonical database alone records which atoms occur, not how often.

## Sources

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, Theorem 5.2, p. 65 (not read; unverified).

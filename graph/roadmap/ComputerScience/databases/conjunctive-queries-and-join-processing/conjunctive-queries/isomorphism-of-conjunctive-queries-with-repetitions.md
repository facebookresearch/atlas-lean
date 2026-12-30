# Isomorphism of conjunctive queries with repeated atoms

Let $Q,Q'$ be conjunctive queries without constants and without inequalities, in which every head variable occurs in the body, over the same schema and of the same output arity. An **isomorphism** for bag semantics is a bijection from the variables occurring in $Q$ to those occurring in $Q'$ that satisfies both conditions:

- The renamed head of $Q$ is the head of $Q'$ in the same order, including repeated positions.
- For every atom, its number of occurrences in the renamed body of $Q$ equals its number in the body of $Q'$. Renaming affects neither relation names nor argument order.

The queries are isomorphic if such a bijection exists. When both variable sets are empty, the only bijection is the empty one, and the condition is that the bodies are equal as multisets of atoms.

## Depends on

- [CQ](conjunctive-queries-and-the-chandra-merlin-theor/cq.md), for conjunctive queries without constants

## Proof depends on

None.

## Expansion

A good expansion starts by checking the definition against §5 of the source cited below, p. 65, which uses one-to-one onto containment mappings in both directions, and gives a page to the equivalence with the single bijection used here.

## Sources

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, p. 65 (not read; unverified).

# Mutual surjections on query occurrences

Let $Q,Q'$ be conjunctive queries without constants or inequalities over a common schema, with the same head arity. Every head variable must occur in the body. A mapping from the first query to the second consists of a map $h$ of their occurring variables carrying the ordered head to the ordered head, and a surjection $p$ from the first body’s positions onto the second’s. For every source position $i$, applying $h$ argument by argument to its atom must give the atom at $p(i)$, with the same relation symbol.

The following are equivalent:

1. The queries are isomorphic with repeated atoms counted.
2. There is such a mapping in each direction with both the variable and position maps bijective.
3. There is such a mapping in each direction, with no additional injectivity requirement.

In the third condition each of the given maps is necessarily bijective on its indicated sets, but the two witnesses need not be chosen as inverses. The equivalence includes Boolean queries and bodies of nullary atoms.

## Depends on

- [CQ](conjunctive-queries-and-the-chandra-merlin-theor/cq.md), for conjunctive queries without constants
- [Conjunctive-query homomorphism](conjunctive-queries-and-the-chandra-merlin-theor/hom.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Isomorphism of conjunctive queries with repeated atoms](isomorphism-of-conjunctive-queries-with-repetitions.md)
- [A type of multiset occurrences](../../../../SetTheory/lists-and-multisets/multiplicities-and-repetitions-in-multisets/a-type-of-multiset-occurrences/a-type-of-multiset-occurrences.md)

## Proof depends on

- [Matching body positions after a variable map](matching-body-positions-after-a-variable-map.md)
- [Lifting a family through a surjection](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/lifting-a-family-through-a-surjection.md)
- [An injective map from a finite set to itself is surjective](../../../../SetTheory/finite-sets/injective-self-map-finite-set-surjective.md)

## Expansion

Use the argument positions of a covered target atom to cover its variables. Then use finiteness twice, once for variables and once for positions. Check that the two-way condition in §5 counts occurrences, not just distinct atoms.

## Sources

Derived here. The matched-position convention is that of `Cslib.Databases.ConjunctiveQueries.BagContainment.OntoOccurrences` in `CSLibExt/Databases/ConjunctiveQueryBagContainment.lean`, restricted to occurring variables. For context see S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, p. 65.

# A domino solution gives an expansion avoiding the finite test

For a nonempty list of dominoes with nonempty words, if the list has a PCP solution then the four-path query $Q_1$ has an atom-injective expansion whose graph does not satisfy $Q_2$ under atom-injective semantics. The graph takes the variables as vertices and the labelled atoms as edges.

## Depends on

- [Four-path query and finite test for a domino list](four-path-queries-for-a-domino-list.md)
- [Expansions and atom-injective expansions of a CRPQ](expansions-of-a-crpq.md)
- [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)

## Proof depends on

- [What the incoming atoms of the finite test detect](what-the-incoming-atoms-of-the-finite-test-detect.md)
- [Top word of a sequence of dominoes](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/top.md)
- [Bottom word of a domino sequence](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/bottom.md)

## Expansion

On the two forward paths match positions by index rank and by letter rank separately. Include the end markers. The two rankings need not place tile boundaries at the same letter positions. Check that a bend would revisit its starting vertex.

## Sources

Derived here for the four-path construction.

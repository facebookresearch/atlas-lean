# An expansion avoiding the finite test gives a domino solution

For a nonempty list of dominoes with nonempty words, let $H$ be the graph of any atom-injective expansion of the four-path query $Q_1$, with variables as vertices and labelled atoms as edges. If $Q_2$ fails on $H$ under atom-injective semantics, the two forward paths encode the same sequence of indices and the same concatenated letter word. In particular that index sequence gives a PCP solution.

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

Start at the common root and follow each backward path outward against its arrows. At a matched position, failure of the simple bend forces the next backward vertex to lie on the forward segment up to the next symbol of the chosen kind. Use its incoming label to exclude every intermediate vertex and to match the end markers.

## Sources

Derived here for the four-path construction.

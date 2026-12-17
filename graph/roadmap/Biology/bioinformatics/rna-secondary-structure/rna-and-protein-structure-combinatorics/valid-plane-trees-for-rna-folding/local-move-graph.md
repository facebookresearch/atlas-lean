# The graph `𝒢_P` of valid local moves

`localMoveGraph A P n` is the simple graph on
`validTrees A P n` built by `SimpleGraph.fromRel` from the relation "`IsType1Move S T` or
`IsType2Move S T`": two trees `S ≠ T` of `𝒱(P)` are adjacent when a local move of type 1 or 2
leads from one to the other. A local move between two trees of `𝒱(P)` is valid in the sense
of Definition 2.5.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Definition 2.5 and Proposition 2.10.

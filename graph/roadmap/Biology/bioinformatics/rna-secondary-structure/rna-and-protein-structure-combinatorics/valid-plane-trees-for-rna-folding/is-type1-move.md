# Local move of type 1

`IsType1Move S S'` holds when there are `i < j < i' < j'` with
`(i, j) ∈ S` and `(i', j') ∈ S` such that a pair `(a, b) ∈ S` has `a < i` and `j < b`
exactly when it has `a < i'` and `j' < b`, and `S' = type1Result S i j i' j'`. Lean
convention: the source's condition that the edges `e(i, j)` and `e(i', j')` be adjacent is
written as this condition on enclosing pairs.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Definition 2.2.

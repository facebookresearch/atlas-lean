# Local move of type 2

`IsType2Move S S'` holds when there are `i < j < i' < j'` with
`(i, j') ∈ S` and `(j, i') ∈ S` such that no pair `(a, b) ∈ S` has `i < a < j` and
`i' < b < j'`, and `S' = type2Result S i j i' j'`. Lean convention: the source's condition
that the edges `e(i, j')` and `e(j, i')` be adjacent is written as this condition.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Definition 2.2.

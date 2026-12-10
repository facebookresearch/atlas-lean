# A type 2 move lowers the total distance

Let `S` be the edge set of a plane tree with
`n` edges and let `i < j < i' < j'` be naturals with `(i, j') ∈ S` and `(j, i') ∈ S` such that
no pair `(a, b) ∈ S` has `i < a < j` and `i' < b < j'`. Then
`totalDistance (type2Result S i j i' j') < totalDistance S`.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), proof of Corollary 3.10.

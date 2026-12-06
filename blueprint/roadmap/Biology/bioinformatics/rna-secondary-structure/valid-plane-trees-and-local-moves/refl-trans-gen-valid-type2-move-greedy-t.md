# Type 2 moves lead to the greedy tree

Let `A` be a complementary alphabet on a type
`α` with decidable equality, `P` a word and `T ∈ validTrees A P n` a `P`-valid plane tree
with `n` edges. Then a finite chain of
valid type 2 moves leads from `T` to the greedy tree:
`Relation.ReflTransGen (ValidType2Move A P n) T (greedyTree A P n)`.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Corollary 3.10.

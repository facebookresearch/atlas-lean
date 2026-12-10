# The greedy tree is a valid plane tree

Let `A` be a complementary alphabet on a type
`α` with decidable equality, `P` a word and `n` a natural such that `validTrees A P n` is
nonempty. Then the pairs recorded by the
greedy algorithm on `p₁ ⋯ p_{2n}` form a `P`-valid plane tree with `n` edges:
`greedyTree A P n ∈ validTrees A P n`.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Theorem 3.4.

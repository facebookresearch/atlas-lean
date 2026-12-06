# The greedy algorithm ends with an empty stack

Let `A` be a complementary alphabet on
a type `α` with decidable equality, `P` a word and `n` a natural such that some `P`-valid
plane tree with `n` edges exists, that is, `validTrees A P n` is nonempty. Then the greedy
algorithm on `p₁ ⋯ p_{2n}` ends with an empty stack: `(greedyRun A P (2 * n)).1 = []`.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Theorem 3.4.

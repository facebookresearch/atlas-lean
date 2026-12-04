# The greedy algorithm

`greedyRun A P k` is the state after reading `p₁ ⋯ p_k`:
`greedyRun A P 0 = ([], ∅)` and `greedyRun A P (k + 1)` is
`greedyStep A P (greedyRun A P k) (k + 1)`. The source's first step, pushing `p₁`, is the
empty-stack case of `greedyStep`. The stack holds positions; the source's stack of letters
is its image under `P`.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Definition 3.2.

# One distinct head word in each block of a de Bruijn sequence

Let `α` be a finite
nonempty alphabet with `k = Fintype.card α` symbols, let `m ≥ 0`, and let `v` be a de Bruijn
sequence of order `m + 1` over `α`, read circularly. Cut the `k ^ (m + 1)` positions of `v` into
the `k ^ m` blocks of `k` consecutive positions `j k, …, j k + k - 1`. Then there are a bijection
`g` from the blocks onto the words of length `m` over `α` and, for each block `j`, a position
`p j` of that block such that `g j` is the head of the edge of `v` at `p j`: the `m` symbols of
`v` at the positions `p j + 1, …, p j + m`, read circularly.

## Sources

- V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets", *Information Processing Letters* 168 (2021), 106085; arXiv:1907.00056v2, Section 2, Lemma 1. The proof uses Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`).

# Becher–Cortés extension of a de Bruijn sequence by one new symbol

Let `α` be a finite
nonempty alphabet with `k = Fintype.card α` symbols and let `n ≥ 1`. For every de Bruijn sequence
`v` of order `n` over `α` (`IsDeBruijn n v`) there is a de Bruijn sequence `w` of order `n` over
`Option α`, the alphabet `α` enlarged by the new symbol `none`, such that
* `v`, with each symbol `a` written `some a`, is a subsequence of `w`: the list `v.map some` is
  obtained from the list `w` by deleting symbols (`List.Sublist`); and
* every `n + 2k - 1` cyclically consecutive symbols of `w` contain `none`: for every position
  `i < w.length`, `none ∈ cyclicWindow w i (n + 2k - 1)`.

## Sources

- V. Becher and L. Cortés, "Extending de Bruijn sequences to larger alphabets", *Information Processing Letters* 168 (2021), 106085, Theorem 1; arXiv:1907.00056, Theorem 1 and its proof in Section 2. The proof follows theirs, with Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`) for their Lemma 1.

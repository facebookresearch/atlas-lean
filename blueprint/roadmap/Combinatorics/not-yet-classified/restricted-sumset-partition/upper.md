# `Property25` fails along some `k = o(N / log N)`

There is a
`k : ℕ → ℕ` with `1 ≤ k N ≤ N` eventually, `k = o(N / log N)`, and
`¬ Property25 (k N) N` for all large `N`.

In `FormalConjectures/GreensOpenProblems/25.lean`, `green_25.upper` uses the fixed
opaque function `green_25.upper.answer`. Here the witness is existentially quantified,
and the last conjunct is "eventually not", which for the same function implies the
upstream "not eventually".
See the module docstring for the exact comparison.

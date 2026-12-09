# Row-wise maximum

**Row-wise maximum** (Gerard 2020, Procedure 1, step 3). `e g = ⨆ n, Λ g n`, the supremum in
`ℝ` of row `g` of `Λ`, written `max_n Λ g n` in the source. With finitely many samples, at least
one, it is the largest entry of the row (`le_rowMax`, `exists_eq_rowMax`). The conventions of
`sSup` on `ℝ` give `e g = 0` in two degenerate cases: with no samples (`N` empty), where the row
is empty, and with infinitely many samples and a row `g` that is not bounded above.

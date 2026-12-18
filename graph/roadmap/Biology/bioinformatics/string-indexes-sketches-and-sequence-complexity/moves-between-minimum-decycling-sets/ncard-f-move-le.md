# An F-move or I-move does not grow a set

For a word `f : Fin k → Fin σ` and a set `M` of
words `Fin (k + 1) → Fin σ` such that every letter `a` has `Fin.cons a f ∈ M` or
`Fin.snoc f a ∈ M`, `(fMove f M).ncard ≤ M.ncard`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 and Supplementary Material Section 2 (each move carries the pebble of $af$ to $fa$ along its pure cycling register).

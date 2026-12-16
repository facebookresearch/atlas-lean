# How far an I-move can lower the remaining path length

For a decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsDecyclingSet M`), a word `f : Fin k → Fin σ` and a number `r` with
`(rightCompanions f \ M).ncard ≤ r` (the move `fMove f M` adds at most `r` right companions),
`remainingPathLength M ≤ (r + 1) * remainingPathLength (fMove f M) + r`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2, Proposition 7 and its proof (a longest path is broken at the added right companions; the bound for general `r` is derived, the source's argument breaks the path once).

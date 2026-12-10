# Over a binary alphabet an I-move adds at most one right companion

For a word
`f : Fin k → Fin 2` and a set `M` of words `Fin (k + 1) → Fin 2` with a valid I-move at `f`
(`IsValidIMove f M`), `(rightCompanions f \ M).ncard ≤ 1`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.2 (the binary I-moves $f|1$ and $f|2$ of Figure 1 c) and d)).

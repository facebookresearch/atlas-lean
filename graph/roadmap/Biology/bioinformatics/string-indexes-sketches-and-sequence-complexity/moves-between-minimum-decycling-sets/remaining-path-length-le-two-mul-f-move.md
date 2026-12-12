# An I-move over the binary alphabet keeps about half the remaining path length

For a
decycling set `M` of words `Fin (k + 1) → Fin 2` (`IsDecyclingSet M`) and a word
`f : Fin k → Fin 2` with a valid I-move (`IsValidIMove f M`),
`remainingPathLength M ≤ 2 * remainingPathLength (fMove f M) + 1`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2, Proposition 7 (an I-move can decrease the remaining path length by half).

# Covering F-moves preserve minimum decycling sets

For a minimum decycling set `M` of words
`Fin (k + 1) → Fin σ` (`IsMinimumDecyclingSet M`) and a word `f : Fin k → Fin σ` such that every
letter `a` has `Fin.cons a f ∈ M` or `Fin.snoc f a ∈ M`, the set `fMove f M` is a minimum
decycling set.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1, Proposition 2, and Section 4.2 (the same argument for I-moves).

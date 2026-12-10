# An F-move raises the remaining path length by at most one

For a decycling set `M` of
words `Fin (k + 1) → Fin σ` (`IsDecyclingSet M`) and any word `f : Fin k → Fin σ`,
`remainingPathLength (fMove f M) ≤ remainingPathLength M + 1`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2, Proposition 7 and its proof (a path avoiding $fM$ can use a left companion of `f` only as its last vertex).

# Valid I-move

For a word `f : Fin k → Fin σ` and a set `M` of words of length $k + 1$, the
I-move at `f` is valid when every letter `a` has $af$ = `Fin.cons a f` in `M` or $fa$ =
`Fin.snoc f a` in `M`, while neither `leftCompanions f ⊆ M` (an F-move) nor
`rightCompanions f ⊆ M` (an RF-move) holds. The move then replaces `M` by `fMove f M`: the left
companions in `M` are exchanged for the matching right companions.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.2 (I-moves $f|m$, which exclude the F-move and the RF-move), and Supplementary Material Section 2, Figure 4 c) (the pebble picture).

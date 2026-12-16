# RF-move

For a word `f : Fin k → Fin σ` and a set `M` of words of length $k + 1$, the
RF-move at `f` gives $(M \setminus \mathrm{rc}(f)) \cup \mathrm{lc}(f)$, with
$\mathrm{rc}(f)$ = `rightCompanions f` and $\mathrm{lc}(f)$ = `leftCompanions f`. The move is valid
when `rightCompanions f ⊆ M`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (RF-moves).

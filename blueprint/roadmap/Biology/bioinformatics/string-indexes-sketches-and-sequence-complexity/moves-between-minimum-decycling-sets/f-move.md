# F-move

For a word `f : Fin k → Fin σ` and a set `M` of words of length $k + 1$, the
F-move at `f` gives $fM = (M \setminus \mathrm{lc}(f)) \cup \mathrm{rc}(f)$, with
$\mathrm{lc}(f)$ = `leftCompanions f` and $\mathrm{rc}(f)$ = `rightCompanions f`. The move is valid
when `leftCompanions f ⊆ M`. The left companions are removed before the right companions are added;
the order matters only for a homopolymer $a^{k+1}$, which `cons_eq_snoc_iff` shows to be both.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (F-moves; the source writes $fM \triangleq M \cup \mathrm{rc}(f) \setminus \mathrm{lc}(f)$ and describes the move as exchanging the left companions for the right ones).

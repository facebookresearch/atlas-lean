# Value of unrepresented entries

If the base-match and base-pair-match cases are enabled only
at entries whose positions are both represented (`repA`, `repB`), every entry of the loop matrix is
the entry at the predecessors plus the gaps, `M(x, y) = M(x*, y*) + (x - x*) γ + (y - y*) γ`, for
every gap score `γ`.

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 3.3.2, Lemma 1.

# Constraint Lang

The regular language constraining variable `x`: the language of the first encoded DFA listed for
`x` in `C`, or all words when `x` is unconstrained (the source's default `r(x) = Σ*`). The source
assigns each variable a single regular language `r(x)`; here that assignment is encoded by a finite
list of DFAs, and only the first entry for `x` counts.

## Sources

- D. Nowotka and M. Wiedenhöft, "The equivalence problem of E-pattern languages with regular constraints is undecidable", Theoretical Computer Science 1083 (2026), article 116126, Section 2 (read in arXiv:2411.07275v1).

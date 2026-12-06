# Time (PH-T) proportionality on a Lexis diagram

A function `R` on the Lexis diagram with
`A` age groups and `P` calendar periods, such as the cross-hazard rate ratio
`RR(a, p) = λj(a, p) / λk(a, p)` of two strata, is PH-T when it depends on the cell `(a, p)` only
through the age group `a` (it is constant across the periods): there is a function `ψ : ℕ → ℝ`
with `R a p = ψ a` at every cell with `1 ≤ a ≤ A` and `1 ≤ p ≤ P`.

## Sources

- P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods, section "Cross-hazard rate ratios: four canonical proportionalities" and Fig. 3, panel B, for cross-hazard rate ratios constant across the rows, that is, across the periods. Stating it for any function on the diagram is original to this formalization.

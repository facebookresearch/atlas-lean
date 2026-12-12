# Cross-sectional (PH-X) proportionality on a Lexis diagram

A function `R` on the Lexis
diagram with `A` age groups and `P` calendar periods, such as the cross-hazard rate ratio
`RR(a, p) = λj(a, p) / λk(a, p)` of two strata, is PH-X when it depends on the cell `(a, p)` only
through the period `p` (it is constant across the age groups): there is a function `χ : ℕ → ℝ`
with `R a p = χ p` at every cell with `1 ≤ a ≤ A` and `1 ≤ p ≤ P`.

## Sources

- P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods, section "Cross-hazard rate ratios: four canonical proportionalities" and Fig. 3, panel C, for cross-hazard rate ratios constant down the columns, that is, across the age groups. Stating it for any function on the diagram is original to this formalization.

# Hazard rate following an age-period-cohort model

On the Lexis diagram with `A` age groups
and `P` calendar periods, a hazard rate `ℓ`, with `ℓ a p` the rate in age group `a` and period `p`,
follows the age-period-cohort model `m` when at every cell `(a, p)` with `1 ≤ a ≤ A` and
`1 ≤ p ≤ P` it is positive and `log ℓ(a, p) = m.μ + m.α a + m.π p + m.γ (p - a)`, the cohort
`p - a` being computed in `ℤ`. Values of `ℓ` off the diagram are unconstrained.

## Sources

- P. S. Rosenberg, A. Miranda-Filho and D. C. Whiteman, Comparative age-period-cohort analysis, BMC Med. Res. Methodol. 23 (2023) 238, Methods: section "Cross-hazard rate ratios: four canonical proportionalities", for sets of hazard rates over one Lexis diagram, each following an age-period-cohort model, and Table 1, footnote a, for a diagram with `A` age groups and `P` calendar periods. The explicit positivity hypothesis, which lets the equation for the logarithm determine the rate, and the encoding cell by cell, which requires nothing off the diagram, are original to this formalization.

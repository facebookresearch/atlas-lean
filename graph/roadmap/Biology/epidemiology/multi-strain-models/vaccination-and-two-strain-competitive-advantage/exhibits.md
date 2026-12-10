# Behaviour classes of the two-strain SIR model with vaccination and other two-strain models

A two-strain model with basic reproduction number `R₀`, strain reproduction numbers `R₁`, `R₂` and
competitive reproduction numbers `R₁₂`, `R₂₁` is said to exhibit

* disease-free behaviour if `R₀ < 1`;
* strain-1-only behaviour if `R₁ > 1 > R₂`, or `R₁, R₂, R₁₂ > 1 > R₂₁`;
* strain-2-only behaviour if `R₂ > 1 > R₁`, or `R₁, R₂, R₂₁ > 1 > R₁₂`;
* co-existence behaviour if `R₁, R₂, R₁₂, R₂₁ > 1`.

These are names for parameter regimes, defined by the five numbers alone; they assert nothing
about the dynamics. For the two-strain SIR model with vaccination the numbers are `R0`, `R1`,
`R2`, `R12` and `R21`.

## Sources

- Johnston, Pell, Pemberton and Rubel, Bull. Math. Biol. 87 (2025) 19, Definition 1 of arXiv:2312.14997.

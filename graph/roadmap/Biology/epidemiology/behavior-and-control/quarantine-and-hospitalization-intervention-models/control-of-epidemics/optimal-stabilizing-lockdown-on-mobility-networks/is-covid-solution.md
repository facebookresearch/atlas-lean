# Two-class network COVID-19 model

On locations `ι` with mixing matrix `A`, `s t i`, `xa t i`
and `xs t i` are the susceptible, asymptomatic infected and symptomatic infected fractions at
location `i`. With transmission rates `β_a`, `β_s`, symptom-onset rate `ε` and recovery rates `r_a`,
`r_s`, the triple solves on `[0, ∞)` (two-sided derivatives at every `t ≥ 0`)
`s_i' = -s_i ∑_j a_ij (β_a xa_j + β_s xs_j)`,
`xa_i' = s_i ∑_j a_ij (β_a xa_j + β_s xs_j) - (ε + r_a) xa_i` and `xs_i' = ε xa_i - r_s xs_i`.

## Sources

- Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923v4 (2022), main text Section 2, Eq. (2.1); Supplementary Information, Section 4.3, Eq. (4.5).

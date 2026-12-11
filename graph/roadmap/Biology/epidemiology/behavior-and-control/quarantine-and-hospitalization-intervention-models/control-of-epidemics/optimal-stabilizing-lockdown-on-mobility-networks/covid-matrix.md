# Linear part of the two-class model

For a mixing matrix `A`, transmission rates `β_a`,
`β_s`, symptom-onset rate `ε`, recovery rates `r_a`, `r_s` and susceptible fractions `σ`, the matrix
`M(σ)` on `ι ⊕ ι` (asymptomatic block first, then symptomatic) is
`M(σ) = [[β_a diag(σ) A - (ε + r_a) I, β_s diag(σ) A], [ε I, -r_s I]]`.

## Sources

- Q. Ma, Y.-Y. Liu and A. Olshevsky, "Optimal Lockdown for Pandemic Control", arXiv:2010.12923v4 (2022), main text Section 2, Eq. (2.2) (the bottom right block `M(t)` at `s(t) = σ`); Supplementary Information, Section 4.3, Eq. (4.5).

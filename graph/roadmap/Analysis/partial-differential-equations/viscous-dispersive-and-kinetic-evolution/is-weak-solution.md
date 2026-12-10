# Is Weak Solution

A **weak solution** of the Smoluchowski coagulation–transport equation with depletion term
`ψ`, inverse population size `δ` (the source takes `δ > 0`) and initial condition `ν`
(Lambert and Schertzer 2020, Definition 1.6): a probability-valued process `μ_t`, `t ≥ 0`, such
that for every test function `f` and every `t ≥ 0`
`⟨μ_t, f⟩ = ⟨ν, f⟩ - ∫_0^t ⟨μ_s, ψ f'⟩ ds + ∫_0^t (1 / (s + δ)) (⟨μ_s ⋆ μ_s, f⟩ - ⟨μ_s, f⟩) ds`,
both time integrands being interval integrable on `[0, t]`. Values `μ t` for `t < 0` are not
read.

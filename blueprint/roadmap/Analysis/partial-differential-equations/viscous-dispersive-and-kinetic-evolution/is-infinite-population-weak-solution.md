# Is Infinite Population Weak Solution

A **weak solution in infinite population** (`δ = 0`) of the Smoluchowski
coagulation–transport equation with depletion term `ψ` (Lambert and Schertzer 2020,
Definition 1.6): a probability-valued process `μ_t`, `t > 0`, with no initial condition, such
that for every test function `f` and all `s, t > 0`
`⟨μ_t, f⟩ = ⟨μ_s, f⟩ - ∫_s^t ⟨μ_u, ψ f'⟩ du + ∫_s^t (1 / u) (⟨μ_u ⋆ μ_u, f⟩ - ⟨μ_u, f⟩) du`,
both time integrands being interval integrable between `s` and `t`. Values `μ t` for `t ≤ 0` are
not read.

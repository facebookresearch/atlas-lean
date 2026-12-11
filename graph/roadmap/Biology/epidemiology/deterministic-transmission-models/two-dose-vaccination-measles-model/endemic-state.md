# Endemic state of the two-dose SVEIR measles model

In the coordinate order
`(S, V₁, V₂, E, I)`: `S* = (α+μ)(γ+δ+μ)/(αβ)`, `V₁* = ηS*/(ρ+σ+μ)`,
`V₂* = σηS*/((ω+μ)(ρ+σ+μ))`, `E* = (γ+δ+μ)I*/α` and `I* = (R₀ − 1)D/(β(ρ+σ+μ))`, where
`D = (η+μ)(ρ+σ+μ) − ρη` and `R₀` is the model's reproduction number. This corrects
Kuddus, Mohiuddin and Rahman (2021), Eq. (15), which prints `ρ+δ+μ` for `ρ+σ+μ` in `V₁*`
and `V₂*` and omits the factor `1/β` in `E*` and `I*`.

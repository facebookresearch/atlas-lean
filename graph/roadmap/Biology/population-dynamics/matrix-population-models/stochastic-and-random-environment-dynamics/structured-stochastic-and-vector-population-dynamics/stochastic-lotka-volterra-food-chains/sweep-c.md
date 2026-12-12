# Forward-sweep coefficients (3.2)

`c₀ = a₀₁/a₀₀` (`pred 0 / comp 0`) and
`cᵢ₊₁ = aᵢ₊₁,ᵢ₊₂/(aᵢ₊₁,ᵢ₊₁ + aᵢ₊₁,ᵢcᵢ)`, with Lean's convention that division by `0` gives `0`.
In the source's numbering `sweepC i` is `c'ᵢ₊₁`, so `c'₁ = a₁₂/a₁₁` and
`c'ⱼ = aⱼ,ⱼ₊₁/(aⱼⱼ + aⱼ,ⱼ₋₁c'ⱼ₋₁)`.

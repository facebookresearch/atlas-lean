# Extending a context by a block

`extendBlock [X₀, .., Xₖ] [φ₀, .., φₖ] Γ` is the context
`Γ, X₀<:φ₀, .., Xₖ<:φₖ`, newest binding first; unmatched names or bounds are dropped.

# Score From Features

For a site of type `t` with raw features `x`, return the capped log₂ fold change
`min (β₀(t) + ∑ ℓ, β(t,ℓ) · normalize(fℓ, t, xℓ)) (cap t)`. Each `fℓ` specifies identity,
linear scaling, or log₁₀ followed by scaling, with percentiles chosen for `t` and `ℓ`.

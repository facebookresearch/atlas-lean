# Reaction Diffusion Field

The vector field of the spatially discrete reaction–diffusion system on `n` compartments
of width `h = 1/n`: at the state `(u, v)`, its `u`-component in compartment `i` is
`γ f(uᵢ, vᵢ) + n² (D u)ᵢ` and its `v`-component is `γ g(uᵢ, vᵢ) + d n² (D v)ᵢ`, where
`D` is `neumannDiffusion n` and `n² = 1/h²`.

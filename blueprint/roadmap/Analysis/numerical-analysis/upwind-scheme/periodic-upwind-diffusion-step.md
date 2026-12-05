# Periodic Upwind Diffusion Step

One explicit periodic upwind–diffusion step sends `v` to the function
`j ↦ (1 - ν - 2 * μ) * v j + (ν + μ) * v (j - 1) + μ * v (j + 1)`.
The parameters `ν` and `μ` are the Courant and diffusion numbers, and `j - 1` and `j + 1`
are taken modulo the number `N` of grid nodes.

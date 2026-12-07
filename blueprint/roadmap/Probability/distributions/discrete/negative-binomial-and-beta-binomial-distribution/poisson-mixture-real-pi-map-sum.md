# Sums of independent mixed Poisson counts

For finite measures `νᵢ`, `i ∈ ι`, concentrated
on `[0, ∞)`, the mixed Poisson mass formula over the image of `⊗ᵢ νᵢ` under `x ↦ ∑ᵢ xᵢ` is, at
`k`, the convolution `∑_{j} ∏ᵢ pᵢ(jᵢ)` over the `j : ι → ℕ` with `∑ᵢ jᵢ = k`, where
`pᵢ = poissonMixtureReal νᵢ`. These are masses, not necessarily probabilities. When each `νᵢ` is a
probability measure, they are laws: if counts `Nᵢ` are independent given independent rates
`Λᵢ ~ νᵢ`, with `Nᵢ ~ Po(Λᵢ)`, then given the rates the total `∑ᵢ Nᵢ` is `Po(∑ᵢ Λᵢ)`, the left
side is its law at `k` and the right side the convolution of the laws of the `Nᵢ`.

# Stochastic food-chain parameters

A number of species `n ≥ 2`, the prey growth rate
`a₁₀ > 0`, death rates `aᵢ₀ > 0` for the predators `0 < i < n`, intraspecific competition
rates `aᵢᵢ > 0` for every species, predation rates `aᵢ,ᵢ₊₁ > 0` below the top predator and
`0` for it, conversion rates `aᵢ,ᵢ₋₁ > 0` for the predators, and a noise factor matrix `Γ`
of size `n × n`, with `E = ΓᵀB`. Coefficients are indexed by `ℕ` (`0`-based); `death 0` and
`conv 0` are unused.

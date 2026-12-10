# Metapop Weight

The weight matrix on the `N` individuals: an individual of patch `i` sends to
each individual of its own patch with `(1 - λ) / Nᵢ`, and to each individual of
patch `j ≠ i` with `λ * w i j / ∑ k, w i k * Nₖ`.

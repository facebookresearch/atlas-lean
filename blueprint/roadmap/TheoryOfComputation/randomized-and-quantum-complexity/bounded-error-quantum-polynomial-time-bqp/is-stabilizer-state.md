# Is Stabilizer State

A vector `ψ` is the *stabilizer state* of `S` when it is an ℓ²-unit vector spanning
`V_S`. Normalization is stated as `∑ x, Complex.normSq (ψ x) = 1`, the Euclidean
normalization of a quantum state: the norm `‖ψ‖` on the bare function type
`(Fin n → ZMod 2) → ℂ` is the sup norm, not the state norm, so `‖ψ‖ = 1` would admit
unnormalized vectors such as `|00⟩ + |11⟩` and reject normalized ones such as
`(|00⟩ + |11⟩) / √2`.

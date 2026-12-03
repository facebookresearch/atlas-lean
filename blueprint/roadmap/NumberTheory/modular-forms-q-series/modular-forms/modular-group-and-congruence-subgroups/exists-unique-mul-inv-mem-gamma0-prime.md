# Right cosets of `Γ₀(p)` for a prime `p`

Let `p` be a prime. The `p + 1` matrices `1`
and `S Tᵏ`, for `k ∈ ZMod p` (that is, `0 ≤ k < p`, through `ZMod.val`), represent the right
cosets of `Γ₀(p)` in `SL(2, ℤ)`: for every `γ ∈ SL(2, ℤ)` there is exactly one index
`i : Option (ZMod p)` with `γ rᵢ⁻¹ ∈ Γ₀(p)`, where `r_none = 1` and `r_(some k) = S T^k`.

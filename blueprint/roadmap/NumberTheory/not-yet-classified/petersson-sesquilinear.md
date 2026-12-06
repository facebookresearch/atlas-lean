# The Petersson pairing is a Hermitian sesquilinear form

For cusp forms of weight `k` on
`Γ₀(N)`, `N ≥ 1`, and `c ∈ ℂ`, the Petersson pairing `⟨f, g⟩` (`CuspForm.petersson`) satisfies
`⟨f₁ + f₂, g⟩ = ⟨f₁, g⟩ + ⟨f₂, g⟩`, `⟨c f, g⟩ = c̄ ⟨f, g⟩`, `⟨f, g₁ + g₂⟩ = ⟨f, g₁⟩ + ⟨f, g₂⟩`,
`⟨f, c g⟩ = c ⟨f, g⟩` and `⟨g, f⟩ = conj ⟨f, g⟩`.

Each identity is the integral over the fundamental set of the corresponding pointwise identity of
`conj f · g · yᵏ` (`petersson_eq_integral_gammaFundamentalSet`); conjugate symmetry integrates
`UpperHalfPlane.petersson_symm`.

## Sources

- worked out here from the definitions.

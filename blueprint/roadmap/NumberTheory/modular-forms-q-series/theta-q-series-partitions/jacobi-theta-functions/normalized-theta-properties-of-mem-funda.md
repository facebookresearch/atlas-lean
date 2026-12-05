# Properties of the normalized theta function

Let `τ` be a point of Siegel's fundamental
domain `𝔉_g`, `y = Im τ`, `Λ = ℤ^g + τ ℤ^g`, and `F_τ` the normalized theta function of `τ`. Let
`(H, χ)` be the Appell–Humbert data on `ℂ^g / Λ` given by `H(z, z') = ᵗz̄ y⁻¹ z'`
(`z, z' ∈ ℂ^g`) and `χ(τ m + n) = (-1)^{ᵗm n}` (`m, n ∈ ℤ^g`).

1. `∫_{(ℝ^g / ℤ^g)²} |F_τ(τ p + q)|² dp dq = 1`, the torus `(ℝ^g / ℤ^g)²` represented by the cube
   `[0, 1)^g × [0, 1)^g`.
2. The function `ϑ_τ : ℂ^g → ℂ` given, for `z = τ p + q` with `p, q ∈ ℝ^g`, by
   `ϑ_τ(z) = F_τ(z) exp(π/2 ᵗz y⁻¹ z - iπ ᵗp τ p)` is holomorphic and is a theta function for the
   Appell–Humbert data `(H, χ)`: for all `z ∈ ℂ^g` and `ω = τ m + n ∈ Λ`,
   `ϑ_τ(z + ω) = ϑ_τ(z) χ(ω) exp(π H(ω, z) + π/2 H(ω, ω))`.
3. `|ϑ_τ(z)| = |F_τ(z)| exp(π/2 H(z, z))` for every `z ∈ ℂ^g`, where `H(z, z)` is real.

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403, Lemme 8.2 and its proof, pp. 396–397, with the Appell–Humbert data `(H_σ, χ_σ)` defined on p. 396.

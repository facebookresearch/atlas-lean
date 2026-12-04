# `V` is Hodge–Tate over `K`

**`V` is Hodge–Tate over `K`** (Fontaine–Ouyang, Definition 6.3; Fontaine, Astérisque 223,
Exposé III, §3.7 p. 142), for a representation `ρ` of `Gal(ℚ̄_p / ℚ_p)` on `V` and a subfield `K`
of `ℚ̄_p`: `V` is `B_HT`-admissible as a representation of `G_K = Gal(ℚ̄_p / K)`, that is, `V` is
finite-dimensional and `dim_{B_HT^{G_K}} (B_HT ⊗_{ℚ_p} V)^{G_K} = dim_{ℚ_p} V`, where
`B_HT = ℂ_p[t, t⁻¹]` carries the action `PadicComplex.hodgeTateAction p`; for `K` finite over
`ℚ_p`, `B_HT^{G_K} = K` (`PadicComplex.fixedSubalgebra_hodgeTateAction`).

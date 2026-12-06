# The Hodge–Tate numbers

**The Hodge–Tate numbers** of a representation `ρ` of `Gal(ℚ̄_p / ℚ_p)` on `V` over a subfield
`K` of `ℚ̄_p`: `hᵢ` is the natural-number dimension (`Module.finrank`, zero for infinite rank)
of `(ℂ_p(-i) ⊗_{ℚ_p} V)^{G_K}` over the field of invariants `ℂ_p^{G_K}`. For `K` finite over
`ℚ_p`, `ℂ_p^{G_K} = K` (`PadicComplex.fixedSubalgebra_galoisAlgHom`), and for `V`
finite-dimensional this is `hᵢ = dim_K (ℂ_p(-i) ⊗_{ℚ_p} V)^{G_K}` (Fontaine–Ouyang,
Definition 6.6). With this convention `ℚ_p(1)` has `h₁ = 1`
(`Representation.hodgeTateNumber_cyclotomic`); its Hodge–Tate weight in the convention of the
literature on automorphic Galois representations is `-1`.

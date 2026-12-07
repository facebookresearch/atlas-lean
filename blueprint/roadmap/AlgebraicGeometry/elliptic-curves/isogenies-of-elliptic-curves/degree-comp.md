# Degrees of isogenies multiply under composition

For isogenies `φ : W₁ → W₂` and
`ψ : W₂ → W₃` of elliptic curves over a field `F`, `deg (ψ ∘ φ) = deg ψ · deg φ`, where the degree
of a nonzero isogeny is the dimension of `F(W₁)` over the image of `φ^*` (`Module.finrank`, `0` on
an infinite extension) and the zero isogeny has degree `0`. For nonzero `φ` and `ψ` this is the
tower law for `F(W₁) ⊇ φ^* F(W₂) ⊇ φ^* ψ^* F(W₃)`; if either factor is zero, so is the composite.

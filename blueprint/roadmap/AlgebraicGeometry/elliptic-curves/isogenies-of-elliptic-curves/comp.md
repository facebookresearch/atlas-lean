# Composition of isogenies

For isogenies `φ : W₁ → W₂` and `ψ : W₂ → W₃` of elliptic
curves over a field `F`, the isogeny `ψ ∘ φ : W₁ → W₃` encoded by the point
`Point.map φ^* P_ψ` of `W₃` over `F(W₁)`, the image of the point `P_ψ` of `W₃` over `F(W₂)` that
encodes `ψ` under the pullback `φ^* : F(W₂) → F(W₁)`; it is `0` when `φ = 0`.

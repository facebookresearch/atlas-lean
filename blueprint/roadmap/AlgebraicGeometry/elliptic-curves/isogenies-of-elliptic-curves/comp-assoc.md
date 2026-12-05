# Composition of isogenies is associative

For isogenies `φ : W₁ → W₂`, `ψ : W₂ → W₃` and
`χ : W₃ → W₄` of elliptic curves over a field, `(χ ∘ ψ) ∘ φ = χ ∘ (ψ ∘ φ)`: for nonzero `φ, ψ` the
composite substitutes rational maps, and the pullbacks compose
(`WeierstrassCurve.Isogeny.pullback_comp`).

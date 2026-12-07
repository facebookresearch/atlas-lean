# The sheaf of relative differentials on affine opens

Let `X` be a scheme over a ring `R`,
with structure morphism `f : X ⟶ Spec R`, and `U ⊆ X` an affine open. There is a unique
isomorphism of `𝒪_X(U)`-modules `Γ(U, Ω_{X/R}) ≅ Ω_{𝒪_X(U)/R}` sending `d_{X/R}(s)` to `d s` for
every `s ∈ 𝒪_X(U)`, where `R` acts on `𝒪_X(U)` through `R → Γ(X, 𝒪_X)` and restriction
(`Scheme.Hom.constToPresheaf`).

## Sources

- the Stacks project, Lemma 29.33.5 (Tag 01UT).

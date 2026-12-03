# Recognizing a pushout of commutative rings

Let `R → S`, `R → A` be ring maps and
`iS : S → B`, `iA : A → B` with `iS ∘ (R → S) = iA ∘ (R → A)`. Suppose `ψ : B → S ⊗[R] A` sends
`iS s ↦ s ⊗ 1` and `iA a ↦ 1 ⊗ a`, and that `iS`, `iA` are jointly epimorphic among ring
endomorphisms of `B` (an endomorphism of `B` fixing the images of `iS` and `iA` is the identity).
Then the square is a pushout in `CommRingCat`, i.e. `S ⊗[R] A ≅ B`.

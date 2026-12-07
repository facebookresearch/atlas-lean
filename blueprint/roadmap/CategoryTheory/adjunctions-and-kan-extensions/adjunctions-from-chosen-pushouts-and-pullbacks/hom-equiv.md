# Hom Equiv

The equivalence `(P ⟶ Y) ≃ (X ⟶ Q)` sends `h` to the pullback lift of
`(s.equiv₁ (inl ≫ h), s.equiv₂ (inr ≫ h))`. Its inverse sends `k` to the pushout
descendant of `(s.equiv₁.symm (k ≫ fst), s.equiv₂.symm (k ≫ snd))`.

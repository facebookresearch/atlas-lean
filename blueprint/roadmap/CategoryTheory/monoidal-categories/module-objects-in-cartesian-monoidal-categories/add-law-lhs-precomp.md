# Add Law Lhs precomp

For `f : M ⟶ N`, the addition constraint satisfies the commuting-square equation:
`(MonoidalClosed.pre f.hom).app P.X ≫ addLawLhs M P = addLawLhs N P ≫ (MonoidalClosed.pre
(f.hom ⊗ₘ f.hom)).app P.X`.

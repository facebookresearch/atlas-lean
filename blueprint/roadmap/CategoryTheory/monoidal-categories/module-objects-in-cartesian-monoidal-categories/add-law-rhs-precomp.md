# Add Law Rhs precomp

For `f : M ⟶ N`, the addition constraint satisfies the commuting-square equation:
`(MonoidalClosed.pre f.hom).app P.X ≫ addLawRhs M P = addLawRhs N P ≫ (MonoidalClosed.pre
(f.hom ⊗ₘ f.hom)).app P.X`.

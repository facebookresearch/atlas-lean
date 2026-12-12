# Smul Law Rhs precomp

For `f : M ⟶ N`, the scalar constraint satisfies the commuting-square equation:
`(MonoidalClosed.pre f.hom).app P.X ≫ smulLawRhs M P = smulLawRhs N P ≫ (MonoidalClosed.pre
(R ◁ f.hom)).app P.X`.

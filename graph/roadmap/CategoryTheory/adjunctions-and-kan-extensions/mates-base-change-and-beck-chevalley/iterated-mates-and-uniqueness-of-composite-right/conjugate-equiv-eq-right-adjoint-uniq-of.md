# Conjugate Equiv eq right Adjoint Uniq of Nat Iso Left hom

Conjugating an invertible comparison of left adjoints agrees with uniqueness of right
adjoints: for `theta : F' ≅ F`,
`conjugateEquiv adj adj' theta.hom = (adj.rightAdjointUniq (adj'.ofNatIsoLeft theta)).hom`.
Both sides are natural transformations `U ⟶ U'` for the two supplied adjunctions.

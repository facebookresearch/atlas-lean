# Lift From Complex commutes

Let `C` be abelian, let `K` be an `ℕ`-indexed chain complex with projective
terms, let `ε : K → Y[0]` be an augmentation, and let `Q` be a projective
resolution of `Z`. The target resolution supplies an epimorphic augmentation
and exact augmentation and successor rows. For `f : Y → Z`, the constructed
map `a = liftFromComplex f K ε Q hK` satisfies
`a ≫ Q.π = ε ≫ (ChainComplex.single₀ C).map f`.

# Lift To Augmented Exact

Let `C` be abelian, let `K,L` be chain complexes indexed by `ℕ`, and let
`ε : K → Y[0]` and `ρ : L → Z[0]` be augmentations. Assume every `K_n` is
projective, `ρ₀` is epimorphic, and the rows `L₁ → L₀ → Z` and
`L_(n+2) → L_(n+1) → L_n` are exact for every `n`.

For `f : Y → Z`, construct the chain map by `ChainComplex.mkHom`. Its degree-zero
component is `Projective.factorThru (ε₀ ≫ f) ρ₀`. Its degree-one component lifts
`K.d 1 0 ≫ a₀` through the augmentation row using `h₀.liftFromProjective`; the
component in degree `n+2` lifts `K.d (n+2) (n+1) ≫ a_(n+1)` through the row `hS n`
using `liftFromProjective`. These lifts satisfy the chain equations. No
projectivity of the target terms is required.

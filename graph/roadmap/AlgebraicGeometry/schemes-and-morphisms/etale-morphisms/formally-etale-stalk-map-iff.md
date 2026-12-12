# Formally Etale stalk Map iff

On affine charts, the stalk map is formally étale exactly at the étale primes: let
`f : X ⟶ Y` be a morphism of schemes, `U` an affine open of `Y`, `V` an affine open of `X` with
`V ≤ f ⁻¹ᵁ U`, and `x` a point of `V`. Then the stalk map `𝒪_{Y,f x} → 𝒪_{X,x}` of `f` is formally
étale if and only if the prime of `x` in `Γ(X, V)` lies in the étale locus
`Algebra.etaleLocus Γ(Y, U) Γ(X, V)` of the ring map `Γ(Y, U) → Γ(X, V)` induced by `f`.

# Tangent Space Equiv Dual Number Points apply coe

For a scheme `X` over a field `k` with a `k`-rational point `p` with underlying point `x`, the
morphism `Spec k[ε] → X` of a tangent vector `v` at `p` is `Spec k[ε] → Spec 𝒪_{X,x} → X`, the
spectrum of the `k`-algebra map `φ_v : 𝒪_{X,x} → k[ε]` of `v` followed by the canonical morphism;
`φ_v` has constant term `c(r)` at `r ∈ 𝒪_{X,x}`, the scalar in `k` with the same residue as `r`,
and `ε`-coefficient `v([m])` at `m ∈ 𝔪_x`
(`IsLocalRing.dualCotangentSpaceEquivAlgHomDualNumber_apply_fst` and `_apply_snd`).

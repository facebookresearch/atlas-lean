# Reduction commutes with field endomorphisms that preserve `O`

In the setting of
`IsGoodModel.reducePoint` (fields `F → K` and `k → L`, a valuation subring `O` of `K`,
`hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), let `σ` be
an `F`-algebra endomorphism of `K` with `O.comap σ = O` (an element `x` of `K` lies in `O` exactly
when `σ x` does), and `τ` a `k`-algebra endomorphism of `L` with `ρ (σ o) = τ (ρ o)` for every
`o ∈ O`. Then for every point `P` of `W⁄K`, `reducePoint hρ (σ P) = τ (reducePoint hρ P)`, where
`σ` and `τ` act on points through `WeierstrassCurve.Affine.Point.map`.

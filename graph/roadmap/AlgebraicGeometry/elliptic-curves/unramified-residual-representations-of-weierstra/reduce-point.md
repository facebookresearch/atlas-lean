# The reduction map on points of a good model

Let `F → K` and `k → L` be fields, `O` a
valuation subring of `K`, `W` a good model over `F` at `O` (`hW : W.IsGoodModel O`), `Er` a
Weierstrass curve over `k`, and `ρ : O →+* L` a ring homomorphism carrying the `O`-form of `W` to
`Er` over `L` (`hρ : hW.model.toAffine.map ρ = Er⁄L`). The reduction map `W(K) → Er(L)` sends an
affine point `(x, y)` with `x ∈ O` (then also `y ∈ O`) to `(ρ x, ρ y)`, and every other point to
`0`.

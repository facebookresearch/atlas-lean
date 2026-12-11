# Reduction is additive on torsion of order a unit of `O`

In the setting of
`IsGoodModel.reducePoint` (fields `F → K` and `k → L`, a valuation subring `O` of `K`,
`hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), let `n` be
a natural number that is a unit of `O` (`(n : K) ∉ O.nonunits`). For points `P` and `Q` of `W⁄K`
with `n • P = 0` and `n • Q = 0`,
`reducePoint hρ (P + Q) = reducePoint hρ P + reducePoint hρ Q`.

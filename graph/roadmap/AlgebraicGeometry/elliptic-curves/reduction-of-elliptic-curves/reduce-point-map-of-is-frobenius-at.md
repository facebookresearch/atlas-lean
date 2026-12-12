# Reduction carries a Frobenius element at `O` to the arithmetic Frobenius

In the setting of
`IsGoodModel.reducePoint` (fields `F → K` and `k → L`, a valuation subring `O` of `K`,
`hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), suppose that
`k` is finite, with `q` elements, and that `ρ` vanishes on the maximal ideal of `O`. Let `σ` be an
automorphism of `K` over `F` that is a Frobenius element at `O` for `q`
(`ValuationSubring.IsFrobeniusAt`: `σ` lies in the decomposition group of `O` and acts on the
residue field of `O` by `x ↦ x ^ q`). Then for every point `P` of `W⁄K`,
`reducePoint hρ (σ P) = φ (reducePoint hρ P)`, where `φ = FiniteField.frobeniusAlgHom k L` is the
arithmetic Frobenius `x ↦ x ^ q` of `L`, and `σ` and `φ` act on points through
`WeierstrassCurve.Affine.Point.map`.

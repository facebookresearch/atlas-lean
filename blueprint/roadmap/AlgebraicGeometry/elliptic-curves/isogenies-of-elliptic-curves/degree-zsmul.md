# Over an algebraically closed field, for `n` invertible in `F`, multiplication by `n` has degree `n²`

**Over an algebraically closed field, for `n` invertible in `F`, multiplication by `n` has
degree `n²`.** Let `W` be an elliptic curve over an algebraically closed field `F` and `n` an
integer with `n ≠ 0` in `F`. The isogeny `[n] : W → W`
(`WeierstrassCurve.Isogeny.zsmul`) has degree `n²`, by
`WeierstrassCurve.Affine.finrank_fieldRange_mulPull` and `pullback_zsmul`.

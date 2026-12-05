# Reduction is injective on torsion of order a unit of `O`

In the setting of
`IsGoodModel.reducePoint` (fields `F → K` and `k → L`, a valuation subring `O` of `K`,
`hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), let `n` be
a natural number that is a unit of `O` (`(n : K) ∉ O.nonunits`). Then `reduceTorsion hρ hn`,
`W(K)[n] →+ Er(L)[n]`, is injective: an `n`-torsion point is `0` or affine with `x ∈ O`, and an
affine point with `x ∈ O` reduces to an affine point.

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter II, Corollary 5.7, p. 66, which states that the reduction map `E(ℚ)_tors → Ē(𝔽_p)` is injective for an elliptic curve `E` over `ℚ` with good reduction at `p` (`p ≠ 2` and `p ∤ Δ`). For `K = ℚ`, `O = ℤ_(p)` and `ρ` the reduction modulo `p`, this theorem is that corollary restricted to the `n`-torsion with `p ∤ n`.

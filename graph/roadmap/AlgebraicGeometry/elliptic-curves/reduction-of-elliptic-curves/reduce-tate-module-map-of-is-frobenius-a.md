# On Tate modules, reduction carries a Frobenius element at `O` to the arithmetic Frobenius

**On Tate modules, reduction carries a Frobenius element at `O` to the arithmetic
Frobenius.** In the setting of `IsGoodModel.reduceTateModule` (fields `F → K` and `k → L`, a
valuation subring `O` of `K`, `hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for
`ρ : O →+* L`, with `K` and `L` algebraically closed and `ℓ` a prime that is a unit of `O`), suppose
that `k` is finite, with `q` elements, and that `ρ` vanishes on the maximal ideal of `O`. Let `σ` be
an automorphism of `K` over `F` that is a Frobenius element at `O` for `q`
(`ValuationSubring.IsFrobeniusAt`). Then the isomorphism `reduceTateModule hρ hℓ` of `ℓ`-adic Tate
modules `T_ℓ(W(K)) ≃ T_ℓ(Er(L))` carries the map induced by `σ` to the one induced by the
arithmetic Frobenius `FiniteField.frobeniusAlgHom k L`, `x ↦ x ^ q` (both through
`WeierstrassCurve.Affine.Point.map` and `TateModule.mapLinearMap`).

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §8, proof of Proposition 8.3, p. 224: for an elliptic curve `E` over `ℚ` with good reduction `E_p` at a prime `p ≠ ℓ`, a Frobenius element at `p` and the arithmetic Frobenius `x ↦ x^p` on the algebraic closure of `𝔽_p` have the same action on `T_ℓ E ≃ T_ℓ E_p`.

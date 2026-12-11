# A Frobenius element at `O` and the arithmetic Frobenius have the same trace on Tate modules

**A Frobenius element at `O` and the arithmetic Frobenius have the same trace on Tate
modules.** In the setting of `IsGoodModel.reduceTateModule` (fields `F → K` and `k → L`, a
valuation subring `O` of `K`, `hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for
`ρ : O →+* L`, with `K` and `L` algebraically closed and `ℓ` a prime that is a unit of `O`), suppose
that `k` is finite, with `q` elements, and that `ρ` vanishes on the maximal ideal of `O`. Let `σ` be
an automorphism of `K` over `F` that is a Frobenius element at `O` for `q`
(`ValuationSubring.IsFrobeniusAt`). Then the trace over `ℤ_ℓ` of the map of `T_ℓ(W(K))` induced by
`σ` equals the trace of the map of `T_ℓ(Er(L))` induced by the arithmetic Frobenius
`FiniteField.frobeniusAlgHom k L`, `x ↦ x ^ q`.

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §8, proof of Proposition 8.3, p. 224, where this identity reduces the trace of `ρ_ℓ(F_p)` on `T_ℓ E` to the trace of the Frobenius on `T_ℓ E_p`.

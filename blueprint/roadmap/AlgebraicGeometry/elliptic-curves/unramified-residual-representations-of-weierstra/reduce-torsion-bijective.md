# Over algebraically closed fields, reduction is bijective on torsion of order a unit of `O`

In the setting of `IsGoodModel.reduceTorsion` (fields `F → K` and `k → L`, a valuation subring `O`
of `K`, `hW : W.IsGoodModel O`, and `hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`),
suppose that `K` and `L` are algebraically closed, and let `n` be a natural number that is a unit of
`O` (`(n : K) ∉ O.nonunits`). Then `reduceTorsion hρ hn : W(K)[n] →+ Er(L)[n]` is bijective: it is
injective, and both groups have `n²` elements.

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §8, proof of Proposition 8.3, p. 224, which states that for an elliptic curve `E` over `ℚ` with good reduction `E_p` at a prime `p ≠ ℓ`, reduction induces an isomorphism `T_ℓ E → T_ℓ E_p`. On the quotients `T_ℓ E / ℓ^m T_ℓ E ≃ E(ℚ^al)_{ℓ^m}` (Chapter III, §3, p. 100) this is the bijectivity of reduction on `ℓ^m`-torsion, the case `K = ℚ^al`, `O` a valuation ring of `ℚ^al` over `p`, `L = 𝔽_p^al` and `n = ℓ^m` of this theorem. The statement for every `n` that is a unit of `O` is not stated there.

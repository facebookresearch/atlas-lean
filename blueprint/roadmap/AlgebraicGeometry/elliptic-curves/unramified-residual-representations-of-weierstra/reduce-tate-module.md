# Over algebraically closed fields, reduction is an isomorphism of `ℓ`-adic Tate modules, for a prime `ℓ` that is a unit of `O`

**Over algebraically closed fields, reduction is an isomorphism of `ℓ`-adic Tate modules, for a
prime `ℓ` that is a unit of `O`.** In the setting of `IsGoodModel.reduceTorsion` (fields `F → K`
and `k → L`, a valuation subring `O` of `K`, `hW : W.IsGoodModel O`, and
`hρ : hW.model.toAffine.map ρ = Er⁄L` for `ρ : O →+* L`), suppose that `K` and `L` are
algebraically closed, and let `ℓ` be a prime that is a unit of `O` (`(ℓ : K) ∉ O.nonunits`). The
reduction isomorphisms `W(K)[ℓ^m] ≃+ Er(L)[ℓ^m]` (`reduceTorsionEquiv`) commute with
multiplication by `ℓ`, and so give a `ℤ_ℓ`-linear isomorphism `T_ℓ(W(K)) ≃ T_ℓ(Er(L))` of Tate
modules, which is reduction on each level (`coe_levelProj_reduceTateModule`).

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §8, proof of Proposition 8.3, p. 224: for an elliptic curve `E` over `ℚ` with good reduction `E_p` at a prime `p ≠ ℓ`, the reduction map `P ↦ P̄` induces an isomorphism `T_ℓ E → T_ℓ E_p`. This is the case `K = ℚ^al`, `O` a valuation ring of `ℚ^al` over `p` and `L = 𝔽_p^al` of this definition; the Tate modules are those of Chapter III, §3, pp. 99–100.

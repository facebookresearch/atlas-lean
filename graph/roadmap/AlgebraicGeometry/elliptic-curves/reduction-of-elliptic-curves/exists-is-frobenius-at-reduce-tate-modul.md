# Over `ℚ`, some Frobenius element at a place of good reduction acts on the Tate module as the arithmetic Frobenius of the reduction

**Over `ℚ`, some Frobenius element at a place of good reduction acts on the Tate module as the
arithmetic Frobenius of the reduction.** Let `p` be a prime, `O` a valuation subring of
`AlgebraicClosure ℚ` lying over `p` (`O.LiesOverPrime p`: `p` is a nonunit of `O`), `W` a
Weierstrass curve over `ℚ` that is a good model at `O` (`hW : W.IsGoodModel O`), `Er` a Weierstrass
curve over `ZMod p`, `L` an algebraically closed field over `ZMod p`, and `ρ : O →+* L` a ring
homomorphism that vanishes on the maximal ideal of `O` and carries the `O`-form of `W` to `Er` over
`L` (`hρ : hW.model.toAffine.map ρ = Er⁄L`). Let `ℓ` be a prime that is a unit of `O`
(`(ℓ : AlgebraicClosure ℚ) ∉ O.nonunits`). Then some automorphism `σ` of `AlgebraicClosure ℚ`
over `ℚ` is a Frobenius element at `O` for `p` (`ValuationSubring.IsFrobeniusAt`), and the
isomorphism `reduceTateModule hρ hℓ` of `ℓ`-adic Tate modules carries the map induced by `σ` to the
one induced by the arithmetic Frobenius `FiniteField.frobeniusAlgHom (ZMod p) L`, `x ↦ x ^ p`.

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge Publishers, 2006, Chapter V, §8, p. 223 (Frobenius elements) and proof of Proposition 8.3, p. 224.

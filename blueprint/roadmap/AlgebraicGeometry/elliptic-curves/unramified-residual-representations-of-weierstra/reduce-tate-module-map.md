# Reduction of Tate modules commutes with field endomorphisms that preserve `O`

In the
setting of `IsGoodModel.reduceTateModule` (`K` and `L` algebraically closed, `ℓ` a prime that is a
unit of `O`), let `σ` be an `F`-algebra endomorphism of `K` with `O.comap σ = O` and `τ` a
`k`-algebra endomorphism of `L` with `ρ (σ o) = τ (ρ o)` for every `o ∈ O`. Then
`reduceTateModule hρ hℓ` carries the map of Tate modules induced by `σ` (through
`WeierstrassCurve.Affine.Point.map` and `TateModule.mapLinearMap`) to the one induced by `τ`. For a
Frobenius element at `p` and the Frobenius of `𝔽_p^al`, this is the compatibility used in Milne,
*Elliptic Curves*, Chapter V, §8, proof of Proposition 8.3, p. 224.

# Semisimplicity descends along a finite Galois extension

Let `K/k` be a finite Galois
extension of fields, `G` a group and `ρ : G → GL_n(k)` a representation. If the representation
`G → GL_n(K)` obtained by extending scalars to `K` is semisimple (its `K[G]`-module is
semisimple), then `ρ` is semisimple (its `k[G]`-module is semisimple). This holds for every finite
extension of finite fields.

The proof, worked out here, averages a projection over the Galois group without dividing by the
degree. For a `G`-stable subspace `U ⊆ kⁿ`, take a `G`-equivariant projection `π` of `Kⁿ` onto
`K ⊗ U`, and `c ∈ K` with `Tr_{K/k}(c) = 1`. The matrix `Σ_σ σ(c) σ(π)` has entries fixed by
`Gal(K/k)`, hence in `k`, and is a `G`-equivariant projection of `kⁿ` onto `U`.

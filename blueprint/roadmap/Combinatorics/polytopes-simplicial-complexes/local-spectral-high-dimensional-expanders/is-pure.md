# Pure simplicial complex of dimension `d`

A finite family `K` of finite subsets of `ℕ`
is pure of dimension `d` when it is a simplicial complex (`IsSimplicialComplex`) and every face
`σ ∈ K` is contained in some `d`-dimensional face, that is, some member of `facesOfCard K (d+1)`
(faces with `d + 1` vertices).

`IsSimplicialComplex` is downward closure (`∀ σ ∈ K, ∀ τ ⊆ σ, τ ∈ K`), so every nonempty `K`
contains `∅` and `facesOfCard K 0 = {∅}`. This matches the sources' `X(-1) = {∅}` convention
(Oppenheim: `Σ(-1)` is the singleton `{∅}`; Lubotzky: `X(-1)` is comprised of the empty set),
so no extra `∅ ∈ K` hypothesis is needed.

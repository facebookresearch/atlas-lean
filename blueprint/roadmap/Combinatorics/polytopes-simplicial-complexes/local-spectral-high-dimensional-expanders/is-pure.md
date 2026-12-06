# Pure simplicial complex of dimension `d`

A finite family `K` of finite subsets of `ℕ` is
pure of dimension `d` when it is a simplicial complex (`IsSimplicialComplex`: `σ ∈ K` and `τ ⊆ σ`
imply `τ ∈ K`) and every face `σ ∈ K` is contained in some member of `facesOfCard K (d + 1)`, a face
with `d + 1` vertices.

## Remarks

Lubotzky (ICM 2018, Section 2.1) fixes `d` as the largest dimension of a face; here `d` is a
parameter, so the empty family is pure of every dimension.

A consequence, not part of the definition: downward closure puts `∅` in every nonempty `K`, so
`facesOfCard K 0 = {∅}`, the sources' convention `X(-1) = {∅}`.

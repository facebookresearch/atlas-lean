# Pure simplicial complex of dimension `d`

A finite family `K` of finite subsets of `ℕ` is
pure of dimension `d` when it is a simplicial complex (`IsSimplicialComplex`: `σ ∈ K` and `τ ⊆ σ`
imply `τ ∈ K`) and every face `σ ∈ K` is contained in some member of `facesOfCard K (d + 1)`, a face
with `d + 1` vertices.

## Remarks

**The source's claims beyond the statement above.** Lubotzky (ICM 2018, §2.1) sets "d = dim X =
max{i | X(i) ≠ ∅}" and assumes that "X is a pure simplicial complex of dimension d, i.e., for every
F ∈ X, there exists G ∈ X(d) with F ⊆ G". Here `d` is a parameter rather than the largest dimension
of a face, so the empty family is pure of every dimension.

A consequence, not part of the definition: downward closure puts `∅` in every nonempty `K`, so
`facesOfCard K 0 = {∅}`, the sources' convention `X(-1) = {∅}`.

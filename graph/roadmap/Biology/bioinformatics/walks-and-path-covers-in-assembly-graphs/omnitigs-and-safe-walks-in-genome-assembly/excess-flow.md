# Excess flow of a path

For a list `P = [u₁, u₂, …, uₖ]` with `k ≥ 2`, the excess flow
is `f u₁ u₂` minus the sum of `f uᵢ v` over all internal vertices `uᵢ` (`2 ≤ i ≤ k - 1`) and
all vertices `v ≠ uᵢ₊₁`. In Lean the inner sum at the pair `(uᵢ, uᵢ₊₁)` is
`∑ v ∈ univ.erase uᵢ₊₁, f uᵢ v`. On lists with fewer than two entries the value is `0`.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 3, Definition 1 (diverging formulation).

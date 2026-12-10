# Converging formulation of the excess flow

Let `f` be a flow graph and let
`Q ++ [a, b]` be a path of `f`. Then its excess flow equals `f a b` minus the sum of `f v uᵢ`
over all internal vertices `uᵢ` and all vertices `v ≠ uᵢ₋₁`. In Lean the inner sum at the pair
`(uᵢ₋₁, uᵢ)` is `∑ v ∈ univ.erase uᵢ₋₁, f v uᵢ`, and these pairs are the pairs of consecutive
vertices of `Q ++ [a]`.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 3, Definition 1 (converging formulation).

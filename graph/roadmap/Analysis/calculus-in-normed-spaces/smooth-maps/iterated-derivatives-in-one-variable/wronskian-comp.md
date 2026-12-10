# The Wronskian under a change of variable

Let `T : 𝕜 → 𝕜` be `C^{n - 1}` at `w` and let
`c : Fin n → 𝕜 → 𝕜` be `C^{n - 1}` at `T w`. Then the Wronskian of the family `fun j => c j ∘ T`
at `w` is `deriv T w ^ (n * (n - 1) / 2) * wronskian c (T w)`.

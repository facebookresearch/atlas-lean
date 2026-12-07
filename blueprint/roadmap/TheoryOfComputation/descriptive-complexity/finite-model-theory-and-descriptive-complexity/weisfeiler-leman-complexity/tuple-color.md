# Tuple colors of `k`-dimensional Weisfeiler–Leman refinement

For fixed `k`, the colors
at round `0` are the pairs of Boolean `k × k` tables, `T₀ = (Fin k → Fin k → Bool) ×
(Fin k → Fin k → Bool)`, and the colors at round `s + 1` are
`Tₛ₊₁ = Tₛ × Multiset (Fin k → Tₛ)`. The type has no graph or vertex argument; which of its
elements a graph realizes is given by `tupleColor`.

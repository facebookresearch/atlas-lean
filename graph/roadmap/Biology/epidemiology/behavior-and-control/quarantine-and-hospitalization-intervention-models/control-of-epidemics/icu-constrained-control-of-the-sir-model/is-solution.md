# Trajectory of the controlled SIR system

`(s, i)` solves
`s' = -(β - u) s i`, `i' = (β - u) s i - γ i` on `[0, ∞)` in the Carathéodory sense: `s` and
`i` are continuous on `[0, ∞)` and, for every `t ≥ 0`,
`s(t) = s(0) - ∫₀ᵗ (β - u) s i` and `i(t) = i(0) + ∫₀ᵗ ((β - u) s i - γ i)`.
This is the source's notion of solution (absolutely continuous functions satisfying the
equations almost everywhere), written in integral form.

## Sources

- Freddi and Goreac, arXiv:2306.10513, eq. (1.1) and Theorem 2.1.

# Vector field of the reduced attitude-switching model

On states indexed by
`Fin 1 ⊕ (Fin 1 ⊕ Fin 2)`, read as `(Y | W | S, P)`, with `Σ̄(Y) = 1 + ψ(Y) + ω(Y)`:
`Y' = ε⁻¹ (R₀ S - 1) Y`, `W' = ω(Y) - Σ̄(Y) W`, `S' = (h + 1) - (h + 1) S - v P - h W - R₀ S Y`
and `P' = ε⁻¹ (ω(Y) S - v P)` (at `ε = 0`, Lean's `0⁻¹ = 0` makes `Y'` and `P'` vanish).

## Sources

- Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Eqs. (2.6) and (2.8).

# Jacobian of the reduced model at its disease-free state

With
`S* = reducedSusceptible m`, `Σ̄ = 1 + ψ(0) + ω(0)`, `ω' = deriv ω 0` and `ψ' = deriv ψ 0`,
indexed by `Fin 1 ⊕ (Fin 1 ⊕ Fin 2)` as `(Y | W | S, P)`: the block lower triangular matrix
`[[a, 0], [c, D]]` with `a = (R₀ S* - 1) / ε`, the column `c` with entries
`ω' - (ψ' + ω') ω(0) / Σ̄`, `-R₀ S*` and `ω' S* / ε`, and `D = [[-Σ̄, 0], [d, B]]` with
`d = (-h, 0)` and `B = [[-(h + 1), -v], [ω(0) / ε, -v / ε]]` (Lean's `x / 0 = 0` applies to
the quotients).

## Sources

- Jiang et al., Math. Biosci. Eng. 22 (2025), 260–289, Appendix A, Eq. (A.3).

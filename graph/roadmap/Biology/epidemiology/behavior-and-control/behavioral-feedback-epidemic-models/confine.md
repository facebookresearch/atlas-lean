# Confinement by the Lyapunov function

Let `(I, S)` solve the normalized SIR model with
reproduction number `R`, with `R₀ > 1` and `ρ > 0`. Let every `I, S > 0` with `V(I, S) ≤ c` lie in
the box `[a₁, b₁] × [a₂, b₂]`, with `0 < η < a₁, a₂`. Suppose `I(0), S(0) > 0`,
`V(I(0), S(0)) ≤ c`, and `R(s) = R₀` whenever the solution has stayed in the open box
`(a₁ - η, b₁ + η) × (a₂ - η, b₂ + η)` on `[0, s]`. Then the solution stays in the closed box and
`V(I(t), S(t)) ≤ V(I(0), S(0))` for all `t ≥ 0`.

## Sources

- Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3).

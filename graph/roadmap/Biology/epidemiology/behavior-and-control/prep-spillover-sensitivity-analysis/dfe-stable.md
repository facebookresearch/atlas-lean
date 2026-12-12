# Local exponential stability of `𝓔₀` (Theorem 2.2, first part)

Let `0 < P.mu`,
`0 < P.recruit j` and `0 ≤ P.delta j` for every group `j`, `0 ≤ P.contact j m` for all `j, m`,
and `P.prep j ≤ 1` for every `j`. If `controlReproductionNumber P < 1`, then there are
`δ, C, α > 0` such that every state `x₀` with `‖x₀ - dfe P‖ < δ` (sup norm) is the initial state
of a solution `x` of system (2) on `[0, ∞)`, and every such solution with `x 0 = x₀` satisfies
`‖x t - dfe P‖ ≤ C * exp (-(α * t)) * ‖x₀ - dfe P‖` for every `t ≥ 0`.

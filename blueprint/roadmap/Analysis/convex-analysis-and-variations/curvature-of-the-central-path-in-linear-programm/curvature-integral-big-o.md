# Monteiro–Tsuchiya bound on the curvature integral

Second, more specific question (the conjecture of the report): there is an absolute constant
`C > 0` such that for all `A ∈ ℝ^{m×n}`, `b`, `c` satisfying the
[standing assumptions](standing-assumptions.md) (`rank A = m`, strictly feasible primal and dual),
with `(x(ν), y(ν), s(ν))` the [central path](is-central-path-point.md) of `min cᵀx`, `Ax = b`,
`x ≥ 0`, `κ(ν) = ‖ν ẋ(ν) ∘ ṡ(ν)‖₂^{1/2}` its [curvature](curvature.md),
`F(∞, 0) = ∫₀^∞ κ(ν)/ν dν` and [`χ̄*_A`](chi-bar-star.md), we have
`F(∞, 0) ≤ C n^{3.5} log(χ̄*_A + n)`, i.e. `F(∞, 0) = O(n^{3.5} log(χ̄*_A + n))`.

Its resolution: [Monteiro–Tsuchiya theorem on the curvature integral of the central path](curvature-integral-big-o-holds.md).

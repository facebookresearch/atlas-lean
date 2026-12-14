# Input

An input: a number `n` of change points, parameters `Params n`, a population `N > 0` and initial
counts `S₀, I₀, R₀ ≥ 0` with `S₀ + I₀ + R₀ = N` (`I₀` is `params.infected0`), positive rates,
strictly increasing change-point times, positive durations, a joined rate
`transmission n params t > 0` for every `t`, recovery rate `μ > 0`, delay `D ≥ 0`, noise `σ > 0` and
weekly amplitude in `[0, 1]`.

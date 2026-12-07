# Survival of the linear birth–death process with time-varying rates

Let the birth and
death rates `b`, `d` be continuous on `[s, ∞)`, with `d ≥ 0` there, and let `p` solve, with values
in `[0, 1]`, the forward Kolmogorov equations of the process started from one individual at time
`s` (`IsForwardSolution b d s p`). Then `1 - p t 0 → 1 / (1 + ∫_s^∞ d u * exp (ρ(s, u)) du)` as
`t → ∞`, the right side being `survivalProb b d s` (`0` when the integral diverges).

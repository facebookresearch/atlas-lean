# Is Geometric Solution

`Y` has the stochastic-exponential form of a solution of `dY = Y (b dt + v dB)` with `Y 0 = y₀`
on `[0, T]`: `Y` is progressive and there is a local Itô integral `J` of `v` against `B` on `[0, T]`
(`IsLocalItoIntegral P F B v T J`) such that, almost surely, `u ↦ b u ω - (v u ω)^2 / 2` is
integrable on `[0, T]`, `t ↦ Y t ω` is continuous on `[0, T]`, and for every `t ≤ T`, `0 < Y t ω`
and `Y t ω = y₀ exp(∫_0^t (b u ω - (v u ω)^2 / 2) du + J t ω)`.

# Delayed HIV/AIDS model: solutions

`(S₀, S₁, S₂, Z, I)` solves the subsystem (1.2) of the
delayed HIV/AIDS model without the removed class: the five functions are continuous on `ℝ`, and
at every `t ≥ 0` their right derivatives are
`S₀'(t) = B - γ S₀(t) Z(t) - β₀ S₀(t) I(t - u) - μ S₀(t)`,
`Sⱼ'(t) = γⱼ S₀(t) Z(t) - βⱼ Sⱼ(t) I(t - u) - μ Sⱼ(t)` for `j = 1, 2`,
`Z'(t) = q I(t) - η Z(t)` and
`I'(t) = β₀ S₀(t) I(t - u) + β₁ S₁(t) I(t - u) + β₂ S₂(t) I(t - u) - μ I(t) - d I(t)`,
with `γ = γ₀ + γ₁ + γ₂` (`Params.γ`). The values of `I` on `[-u, 0]` are its initial history;
the values of the other functions before `0` do not enter.

## Sources

- D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, system (1.2) with initial conditions (1.3).

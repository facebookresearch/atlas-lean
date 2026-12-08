# Caputo derivative of order u with 0 < u ≤ 1

For `0 < t`, `HasCaputoDerivAt u f v t` says
`v` is the Caputo derivative of order `u` of `f` at `t`, with lower terminal `0`: for
`0 < u < 1`, `f` is differentiable on `(0, t)`, `ξ ↦ (t - ξ)^(-u) * f'(ξ)` is integrable on
`[0, t]` and `v = Γ(1 - u)⁻¹ * ∫₀ᵗ (t - ξ)^(-u) * f'(ξ) dξ`; for `u = 1`, `v = f'(t)`. The value
`f 0` does not enter.

## Sources

- Vatsal VH, Jha BK, Singh TP, "To study the effect of ER flux with buffer on the neuronal calcium", The European Physical Journal Plus 138 (2023), https://doi.org/10.1140/epjp/s13360-023-04077-z, Eq. (3) with `n = 1`.

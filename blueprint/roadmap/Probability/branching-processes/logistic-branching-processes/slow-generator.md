# Slow Generator

The **operator of order `1`** at carrying capacity with competition parameter `m`, selection
parameters `sp`, `sm`, offspring variances `vp`, `vm` and mutation parameters `θp`, `θm`: for
`f : ℝ × ℝ → ℝ` and `x = (x₊, x₋)`,

`B f (x) = (sp x₊ + θm x₋ - θp x₊) ∂₊ f (x) + (sm x₋ + θp x₊ - θm x₋) ∂₋ f (x)`
`    + (x₊ (vp + m (x₊ + x₋)) ∂₊² f (x) + x₋ (vm + m (x₊ + x₋)) ∂₋² f (x)) / 2`,

with `∂₊`, `∂₋` the derivatives along `(1, 0)` and `(0, 1)` (`lineDeriv`, `0` where they do not
exist).

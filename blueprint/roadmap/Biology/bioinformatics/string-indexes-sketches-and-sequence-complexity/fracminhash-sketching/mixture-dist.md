# Mixture Dist

For positive `k` and nonnegative tree distances `d₁ = AR`, `d₂ = BR`, `d₃ = AB`, equation (4)
returns one minus the `k`th root of twice the modeled mixture intersection fraction divided by
`3 - sharedFraction k d₃`. The triple overlap uses half the sum of tree distances. At `k = 0`
the exponent is zero and Lean's `rpow` is one, so the expression is zero, not a root estimate.

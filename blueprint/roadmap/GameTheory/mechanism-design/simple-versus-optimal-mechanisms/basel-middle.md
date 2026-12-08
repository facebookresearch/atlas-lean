# Truncation of the unit-scale tail integral

For `1 < a < b`, the lower Lebesgue integral
over `t ∈ (a, b)` of `tailBound (1 / t)` (the integrand of `lintegral_tailBound` at `A = 1`) is at
least `π²/6 - 1 - (a - 1) - 1/b`, as an inequality in `ℝ≥0∞`. The left side is
`ENNReal.ofReal` of that number, so the bound says nothing when the number is negative.

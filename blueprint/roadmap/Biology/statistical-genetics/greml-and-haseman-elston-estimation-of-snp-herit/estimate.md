# Estimate

The moment estimate `σ̂ = S⁻¹ q`, with `S = momentMatrix p X A` and `qᵢ = yᵀ Aᵢ y`
(`quadratic`), not truncated at zero; `S⁻¹` is Mathlib's matrix inverse, which is `0` when `S`
is singular, so the estimate is then `0`.

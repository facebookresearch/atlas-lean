# The normalized linear flow keeps total mass one

Let `W` be a real square matrix on a
finite index type and let `x : ℝ → (ι → ℝ)` satisfy `x' = xᵀ W - (∑ₖ (xᵀ W)ₖ) xᵀ` at every
`t ≥ 0`. If `∑ᵢ xᵢ(0) = 1`, then `∑ᵢ xᵢ(t) = 1` for every `t ≥ 0`.

## Sources

- derived here (`1 - ∑ᵢ xᵢ` solves the linear equation `d' = -φ d` with the continuous coefficient `φ = ∑ₖ (xᵀ W)ₖ`, so `MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul` applies).

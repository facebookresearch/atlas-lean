# The limit is largest at the true parameter

**The limit is largest at the true parameter** (Arribas-Gil and Matias 2011, Theorem, part ii).
Let `α` be finite, `P` a probability measure, `θ₀` and `θ` parameters in `Θ₀` (`InThetaZero`), and
let `e`, `x`, `y` have the law of `θ₀` (`IsPathLaw θ₀ P e x y`). Write `w_t(θ)` for
`θ.pathCriterion (e ω) (x ω) (y ω) t` and `E` for the expectation under `P`. Then the normalized
expectations `t⁻¹ E w_t(θ)` and `t⁻¹ E w_t(θ₀)` converge to limits `w` and `w₀` with `w ≤ w₀`, and
`w < w₀` when (A) `θ.meanStep ≠ c • θ₀.meanStep` for every `c > 0` (the mean steps `E_θ(ε₁)`,
`E_θ₀(ε₁)`, `Param.meanStep`), or (B) both `θ₀` and `θ` satisfy the marginal conditions
(`Param.HasMarginals`) and `θ.f ≠ θ₀.f` or `θ.g ≠ θ₀.g`.

## Sources

- A. Arribas-Gil and C. Matias, arXiv:1107.2798 (2011), Section 3, Theorem, part ii).

# Modular forms on an arithmetic subgroup form a finite-dimensional space

For an
arithmetic subgroup `𝒢` of `GL(2, ℝ)` of determinant one with `1` as a strict period, the modular
forms of weight `k` on `𝒢` form a finite-dimensional complex vector space: by the Sturm bound
(`ModularForm.sturm_bound_of_isArithmetic`), a form is determined by the first
`(k * [𝒮ℒ : 𝒮ℒ ∩ 𝒢]).toNat / 12 + 1` coefficients of its `q`-expansion, with `𝒮ℒ` the image of
`SL(2, ℤ)` and `[𝒮ℒ : 𝒮ℒ ∩ 𝒢]` the relative index `𝒢.relIndex 𝒮ℒ`.

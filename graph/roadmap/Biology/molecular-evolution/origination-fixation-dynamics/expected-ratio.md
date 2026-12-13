# Expected ratio of two mutation types

**Expected ratio of two mutation types** (Gao et al. 2023, Materials and methods). For
mutation types `1` and `2` with parental-age effects `e₁` and `e₂`, the ratio of their model mean
counts per generation (`expectedCount`) at paternal age `Gp` and maternal age `Gm`, which is the
ratio of their expected counts where the four parental means are nonnegative,
`ρ₁₂(Gp, Gm) = expectedCount e₁ Gp Gm / expectedCount e₂ Gp Gm`, that is
`((βp¹ * Gp + αp¹) + (βm¹ * Gm + αm¹)) / ((βp² * Gp + αp²) + (βm² * Gm + αm²))` with
`βp¹ = e₁.paternalSlope`, `αp¹ = e₁.paternalIntercept`, `βm¹ = e₁.maternalSlope`,
`αm¹ = e₁.maternalIntercept`, and likewise for `e₂`. It is `0` when `expectedCount e₂ Gp Gm = 0`
(Lean's `x / 0 = 0`).

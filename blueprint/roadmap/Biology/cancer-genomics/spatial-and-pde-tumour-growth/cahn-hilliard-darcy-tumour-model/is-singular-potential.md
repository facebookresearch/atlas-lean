# Assumptions (A1) and (A1)′ on the singular part of the potential

For constants `Θ` and
`Θ₀`, the function `F : ℝ → ℝ` (used on `[-1, 1]`) satisfies:
* (A1) `F` is continuous on `[-1, 1]` and `C²` on `(-1, 1)`, `F'(s) → -∞` as `s → -1⁺` and
  `F'(s) → +∞` as `s → 1⁻`, `F'' ≥ Θ > 0` on `(-1, 1)`, `Θ₀ > Θ`, and for some `κ ∈ (0, 1)`, `F''`
  is non-decreasing on `[1 - κ, 1)` and non-increasing on `(-1, -1 + κ]`;
* (A1)′ `F` is `C⁵` on `(-1, 1)`, `F'''(s) s ≥ 0` and `F⁽⁴⁾(s) > 0` for
  `s ∈ (-1, -1 + κ] ∪ [1 - κ, 1)` (the same `κ`, as in the source's Remark 3.3), and
  `|F''(s)| ≤ C e^{C |F'(s)|}` on `(-1, 1)` for a constant `C > 0`.

Derivatives are classical (`deriv`, `iteratedDeriv`), on the open interval `(-1, 1)`. The source's
normalization `F(0) = F'(0) = 0` is "without loss of generality" and is not assumed.

## Sources

- M. Abatangelo, C. Cavaterra, M. Grasselli and H. Wu, arXiv:2308.01569v3 (2024), Section 3, (A1) and (A1)′.

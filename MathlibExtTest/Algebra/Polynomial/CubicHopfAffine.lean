/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.CubicHopfAffine
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for Hopf crossings in affine families of real cubics

Concrete instances of the results of `MathlibExt.Algebra.Polynomial.CubicHopfAffine`: an affine
family with all three coefficients moving, a cubic beyond the Routh–Hurwitz boundary (and one
inside it, as a contrast), and the three sign cases of a quadratic with positive end coefficients,
with asymmetric coefficients.
-/

@[expose] public section

namespace MathlibExtTest.Algebra.Polynomial.CubicHopfAffine

open MathlibExt.CubicHopf

/-- **Root curve of a concrete affine family.** For
`z³ + (2 + (μ - 3)) z² + (1 + 2 (μ - 3)) z + (2 - (μ - 3))`, on the Routh–Hurwitz boundary at
`μ = 3` (`2 = 2 · 1`), a root curve through `i` has `Re λ'(3) = -(1 · 1 + 2 · 2 + 1) / 10 = -3/5`.

Source: Della Marca, d'Onofrio, Sensi and Sottile (2023), arXiv:2303.14248v1, Section 3, proof of
Theorem 2 (non-zero speed at a Hopf point); test instance. -/
theorem root_curve_example :
    ∃ (lam : ℝ → ℂ) (lam' : ℂ),
      (∀ᶠ μ in nhds 3, lam μ ^ 3 + ((2 + (μ - 3) * 1 : ℝ) : ℂ) * lam μ ^ 2 +
        ((1 + (μ - 3) * 2 : ℝ) : ℂ) * lam μ + ((2 + (μ - 3) * (-1) : ℝ) : ℂ) = 0) ∧
      lam 3 = (√1 : ℂ) * Complex.I ∧ HasDerivAt lam lam' 3 ∧ lam'.re = -3 / 5 := by
  obtain ⟨lam, lam', h1, h2, h3, h4⟩ := exists_root_curve_affine (a₀ := 2) (a₁ := 1) (a₂ := 2)
    (e₀ := -1) (e₁ := 2) (e₂ := 1) (μ₀ := 3) one_pos (by norm_num) (by norm_num)
  exact ⟨lam, lam', h1, h2, h3, by rw [h4]; norm_num⟩

-- A family with non-unit `a₁ = 4` and `a₂ = 3`: on the boundary at `μ = 1` (`12 = 3 · 4`) a root
-- curve passes through `2i` with `Re λ'(1) = -(1 · 4 + 3 · 2 + 1) / (2 (4 + 3²)) = -11/26`.
example : ∃ (lam : ℝ → ℂ) (lam' : ℂ),
    (∀ᶠ μ in nhds 1, lam μ ^ 3 + ((3 + (μ - 1) * 1 : ℝ) : ℂ) * lam μ ^ 2 +
      ((4 + (μ - 1) * 2 : ℝ) : ℂ) * lam μ + ((12 + (μ - 1) * (-1) : ℝ) : ℂ) = 0) ∧
    lam 1 = 2 * Complex.I ∧ HasDerivAt lam lam' 1 ∧ lam'.re = -11 / 26 := by
  obtain ⟨lam, lam', h1, h2, h3, h4⟩ := exists_root_curve_affine (a₀ := 12) (a₁ := 4) (a₂ := 3)
    (e₀ := -1) (e₁ := 2) (e₂ := 1) (μ₀ := 1) (by norm_num) (by norm_num) (by norm_num)
  have hs : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  exact ⟨lam, lam', h1, by rw [h2, hs]; norm_num, h3, by rw [h4]; norm_num⟩

-- `z³ + z² + z + 2` (with `1 · 1 < 2`) has a root in the right half-plane.
example : ∃ z : ℂ, z ^ 3 + ((1 : ℝ) : ℂ) * z ^ 2 + ((1 : ℝ) : ℂ) * z + ((2 : ℝ) : ℂ) = 0 ∧
    0 < z.re :=
  exists_root_re_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Contrast: `z³ + 2 z² + 3 z + 5` (with `5 < 2 · 3`) has every root in the left half-plane.
example : ∀ z : ℂ, z ^ 3 + ((2 : ℝ) : ℂ) * z ^ 2 + ((3 : ℝ) : ℂ) * z + ((5 : ℝ) : ℂ) = 0 →
    z.re < 0 :=
  (MetaMathlibExt.routhHurwitzCubic_iff 5 3 2).2 (by norm_num)

-- `2 x² - 3 x + 2` with `-3 + 2 √(2 · 2) = 1 > 0` is positive at `x = 3/4`, its minimum.
example : 0 < 2 * (3 / 4 : ℝ) ^ 2 + (-3) * (3 / 4) + 2 := by
  have h : √((2 : ℝ) * 2) = 2 := by
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  exact quadratic_pos_of_pos (by norm_num) (by norm_num) (by rw [h]; norm_num) (by norm_num)

-- Without `b₁ + 2 √(b₀ b₂) > 0` positivity fails: `2 x² - 5 x + 2` is `-1` at `x = 1`.
example : 2 * (1 : ℝ) ^ 2 + (-5) * 1 + 2 < 0 := by norm_num

-- `4 x² - 12 x + 9 = 4 (x - 3/2)²` since `-12 + 2 √(4 · 9) = 0`.
example (x : ℝ) : 4 * x ^ 2 + (-12) * x + 9 = 4 * (x - 3 / 2) ^ 2 := by
  have h : √((4 : ℝ) * 9) = 6 := by
    rw [show (4 : ℝ) * 9 = 6 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h' : √((9 : ℝ) / 4) = 3 / 2 := by
    rw [show (9 : ℝ) / 4 = (3 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [quadratic_eq_mul_sq_of_eq_zero (by norm_num) (by norm_num) (by rw [h]; norm_num) x, h']

-- `2 x² - 7 x + 3` with `-7 + 2 √6 < 0` has `Δ = 25`, roots `1/2 < 3`, is negative exactly
-- between them, and has slopes `∓5` there.
example : (0 : ℝ) < (-7) ^ 2 - 4 * 2 * 3 ∧
    (-(-7 : ℝ) - √((-7) ^ 2 - 4 * 2 * 3)) / (2 * 2) = 1 / 2 ∧
    (-(-7 : ℝ) + √((-7) ^ 2 - 4 * 2 * 3)) / (2 * 2) = 3 ∧
    (2 * (1 : ℝ) ^ 2 + (-7) * 1 + 3 < 0) ∧ ¬ (2 * (4 : ℝ) ^ 2 + (-7) * 4 + 3 < 0) ∧
    2 * 2 * ((-(-7 : ℝ) - √((-7) ^ 2 - 4 * 2 * 3)) / (2 * 2)) + (-7) = -5 := by
  have hs : √((-7 : ℝ) ^ 2 - 4 * 2 * 3) = 5 := by
    rw [show (-7 : ℝ) ^ 2 - 4 * 2 * 3 = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h6 : √((2 : ℝ) * 3) < 5 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨hΔ, -, -, -, hiff, hd₁, -⟩ :=
    quadratic_neg_iff_of_neg (b₀ := 2) (b₁ := -7) (b₂ := 3) (by norm_num) (by norm_num)
      (by norm_num at h6 ⊢; linarith)
  rw [hs] at hiff hd₁
  refine ⟨hΔ, by rw [hs]; norm_num, by rw [hs]; norm_num, (hiff 1).2 (by norm_num),
    fun h => by linarith [((hiff 4).1 h).2], by rw [hs]; norm_num⟩

end MathlibExtTest.Algebra.Polynomial.CubicHopfAffine

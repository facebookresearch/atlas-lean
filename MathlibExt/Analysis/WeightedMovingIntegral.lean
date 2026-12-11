/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translation estimates for a weighted moving integral -/

@[expose] public section

open MeasureTheory Set

namespace intervalIntegral

/-- Let `a ≤ b` be real lags. Suppose `f` is interval integrable on every finite interval,
`|f| ≤ M`, and `w` is continuous, bounded by one in absolute value, and satisfies
`|w x - w y| ≤ D |x - y|`. The integral of `f u * w (t-u)` over `[t-b,t-a]` changes by at
most `M * (2 + D * (b-a)) * |t-s|`. The two moving endpoints each contribute one copy of `M`.

Sources: Derived here from the moving-window argument of Arlot, Marmi and Papini, *Coupling
the Yoccoz–Birkeland population model with price dynamics*, §4, proof of Proposition 4.2. -/
theorem abs_sub_weighted_movingIntegral_le {a b M D : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : ∀ u v, IntervalIntegrable f volume u v) (hfM : ∀ u, |f u| ≤ M)
    (hw : Continuous w) (hw1 : ∀ u, |w u| ≤ 1)
    (hwD : ∀ x y, |w x - w y| ≤ D * |x - y|) (t s : ℝ) :
    |(∫ u in t - b..t - a, f u * w (t - u)) - ∫ u in s - b..s - a, f u * w (s - u)| ≤
      M * (2 + D * (b - a)) * |t - s| := by
  let g (r u : ℝ) := f u * w (r - u)
  have hi (r u v : ℝ) : IntervalIntegrable (g r) volume u v :=
    (hf u v).mul_continuousOn (hw.comp (continuous_const.sub continuous_id)).continuousOn
  have hM := (abs_nonneg (f 0)).trans (hfM 0)
  have edge (r u v : ℝ) : |∫ x in u..v, g r x| ≤ M * |v-u| := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    intro x _
    rw [Real.norm_eq_abs]
    calc |f x * w (r - x)| = |f x| * |w (r - x)| := abs_mul _ _
         _ ≤ M * 1 := mul_le_mul (hfM _) (hw1 _) (abs_nonneg _) hM
         _ = M := mul_one _
  have ends : |(∫ x in t-b..t-a, g t x) - ∫ x in s-b..s-a, g t x| ≤
      M * |t-s| + M * |t-s| := by
    rw [integral_interval_sub_interval_comm' (hi ..) (hi ..) (hi ..)]
    refine (abs_sub_le _ 0 _).trans ?_
    simpa only [sub_zero, zero_sub, abs_neg, sub_sub_sub_cancel_right] using
      add_le_add (edge t (s-a) (t-a)) (edge t (s-b) (t-b))
  have mid : |(∫ x in s-b..s-a, g t x) - ∫ x in s-b..s-a, g s x| ≤
      (M * (D * |t-s|)) * (b-a) := by
    rw [← integral_sub (hi ..) (hi ..)]
    have h := norm_integral_le_of_norm_le_const (a := s-b) (b := s-a)
      (C := M * (D * |t-s|)) (f := fun u => g t u - g s u) (by
        intro u _
        change |f u * w (t-u) - f u * w (s-u)| ≤ _
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hfM _) (by simpa only [sub_sub_sub_cancel_right] using hwD (t-u) (s-u))
          (abs_nonneg _) hM)
    simpa only [Real.norm_eq_abs, show s-a-(s-b) = b-a by ring, abs_of_nonneg (sub_nonneg.mpr hab)]
      using h
  change |(∫ x in t-b..t-a, g t x) - ∫ x in s-b..s-a, g s x| ≤ _
  calc _ ≤ |(∫ x in t-b..t-a, g t x) - ∫ x in s-b..s-a, g t x| +
      |(∫ x in s-b..s-a, g t x) - ∫ x in s-b..s-a, g s x| := abs_sub_le _ _ _
       _ ≤ _ := (add_le_add ends mid).trans_eq (by ring)

end intervalIntegral

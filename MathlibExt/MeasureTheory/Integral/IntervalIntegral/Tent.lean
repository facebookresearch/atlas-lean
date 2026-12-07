/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Tent functions

The tent function on the base `[c, c + ε]` is `x ↦ max 0 (min (x - c) (c + ε - x))`: continuous,
nonnegative, zero outside `(c, c + ε)` (`tent`). Products `k · tent` compare as the bounds of `k`
on the base do (`mul_tent_ge`, `mul_tent_le`), and a tent function whose base lies in `[a, b]`
has positive integral over `[a, b]` (`integral_tent_pos`). Tent functions serve as continuous test
functions supported in a small interval.

## Main definitions

* `tent`: the tent function on `[c, c + ε]`.

## Main results

* `continuous_tent`, `tent_nonneg`, `tent_eq_zero_of_le`, `tent_eq_zero_of_ge`: basic properties.
* `mul_tent_ge`, `mul_tent_le`: products with bounded functions.
* `integral_tent_pos`: the integral is positive.
-/

@[expose] public section

open Set Filter MeasureTheory

namespace MathlibExt.MeasureTheory.Tent

/-- **Tent function.** The tent function on the base `[c, c + ε]`,
`x ↦ max 0 (min (x - c) (c + ε - x))`.

Source: introduced here. -/
noncomputable def tent (c ε x : ℝ) : ℝ := max 0 (min (x - c) (c + ε - x))

/-- **Tent functions are continuous.**

Source: derived here. -/
theorem continuous_tent (c ε : ℝ) : Continuous (tent c ε) :=
  continuous_const.max
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))

/-- **Tent functions are nonnegative.**

Source: derived here. -/
theorem tent_nonneg (c ε x : ℝ) : 0 ≤ tent c ε x := le_max_left _ _

/-- **A tent function vanishes left of its base.** `tent c ε x = 0` for `x ≤ c`.

Source: derived here. -/
theorem tent_eq_zero_of_le {c ε x : ℝ} (h : x ≤ c) : tent c ε x = 0 :=
  max_eq_left (min_le_of_left_le (by linarith))

/-- **A tent function vanishes right of its base.** `tent c ε x = 0` for `x ≥ c + ε`.

Source: derived here. -/
theorem tent_eq_zero_of_ge {c ε x : ℝ} (h : c + ε ≤ x) : tent c ε x = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

/-- **Lower bounds pass to products with a tent function.** If `m ≤ k` on `[c, c + ε]`, then
`m · tent c ε x ≤ k x · tent c ε x` for every `x`.

Source: derived here. -/
theorem mul_tent_ge {c ε m : ℝ} {k : ℝ → ℝ} (hk : ∀ x ∈ Icc c (c + ε), m ≤ k x) (x : ℝ) :
    m * tent c ε x ≤ k x * tent c ε x := by
  by_cases h1 : x ≤ c
  · rw [tent_eq_zero_of_le h1]; simp
  by_cases h2 : c + ε ≤ x
  · rw [tent_eq_zero_of_ge h2]; simp
  push Not at h1 h2
  exact mul_le_mul_of_nonneg_right (hk x ⟨h1.le, h2.le⟩) (tent_nonneg _ _ _)

/-- **Upper bounds pass to products with a tent function.** If `k ≤ m` on `[c, c + ε]`, then
`k x · tent c ε x ≤ m · tent c ε x` for every `x`.

Source: derived here. -/
theorem mul_tent_le {c ε m : ℝ} {k : ℝ → ℝ} (hk : ∀ x ∈ Icc c (c + ε), k x ≤ m) (x : ℝ) :
    k x * tent c ε x ≤ m * tent c ε x := by
  have := mul_tent_ge (k := fun x => -k x) (m := -m) (fun x hx => neg_le_neg (hk x hx)) x
  linarith

/-- **A tent function has positive integral.** If `ε > 0` and `[c, c + ε] ⊆ [a, b]`, then
`∫ₐᵇ tent c ε > 0`.

Source: derived here. -/
theorem integral_tent_pos {a b c ε : ℝ} (hc : a ≤ c) (hε : 0 < ε) (hcε : c + ε ≤ b) :
    0 < ∫ x in a..b, tent c ε x := by
  have hpos : 0 < ∫ x in c..c + ε, tent c ε x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_tent c ε).intervalIntegrable _ _) (fun x hx => ?_) (by linarith)
    exact lt_max_of_lt_right (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  refine hpos.trans_le (intervalIntegral.integral_mono_interval hc (by linarith) hcε
    (Eventually.of_forall fun x => tent_nonneg c ε x)
    ((continuous_tent c ε).intervalIntegrable _ _))

end MathlibExt.MeasureTheory.Tent

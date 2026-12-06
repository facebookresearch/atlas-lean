/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A function stays below its initial value where its derivative is nonpositive

If `q : ℝ → ℝ` is differentiable on `[0, ∞)`, `q 0 < R`, and `q' ≤ 0` wherever `q < R`, then
`q` never exceeds `q 0` on `[0, ∞)`. This is the fencing theorem
`image_le_of_deriv_right_lt_deriv_boundary` applied with the barriers `q 0 + η t`, `η → 0`.

## Main results

* `le_apply_zero_of_deriv_nonpos_of_lt`: the statement above.
-/

@[expose] public section

open Set

/-- **A function stays below its initial value where its derivative is nonpositive.** Let
`q : ℝ → ℝ` have derivative `q' t` at every `t ≥ 0`, let `q 0 < R`, and suppose that `q' t ≤ 0`
at every `t ≥ 0` with `q t < R`. Then `q t ≤ q 0` for every `t ≥ 0`.

Source: derived here. -/
theorem le_apply_zero_of_deriv_nonpos_of_lt {q q' : ℝ → ℝ} {R : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt q (q' t) t) (h0 : q 0 < R)
    (hneg : ∀ t, 0 ≤ t → q t < R → q' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) : q t ≤ q 0 := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set η := min ε (R - q 0) / (2 * (t + 1)) with hη_def
  have hR : 0 < R - q 0 := sub_pos.2 h0
  have hη : 0 < η := by positivity
  have hηt : η * t < min ε (R - q 0) := by
    have h1 : η * (t + 1) = min ε (R - q 0) / 2 := by
      rw [hη_def]
      field_simp
    have h2 : 0 < min ε (R - q 0) := lt_min hε hR
    nlinarith
  have hfence := image_le_of_deriv_right_lt_deriv_boundary (f := q) (a := 0) (b := t)
    (B := fun s => q 0 + η * s) (B' := fun _ => η)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) (by simp)
    (fun s => (HasDerivAt.add (hasDerivAt_const s (q 0))
      (HasDerivAt.const_mul η (hasDerivAt_id s))).congr_deriv (by ring))
    (fun s hs hqs => by
      have hlt : q s < R := by
        rw [hqs]
        have : η * s ≤ η * t := mul_le_mul_of_nonneg_left hs.2.le hη.le
        linarith [min_le_right ε (R - q 0)]
      linarith [hneg s hs.1 hlt])
    ⟨ht, le_rfl⟩
  have : q t ≤ q 0 + η * t := hfence
  linarith [min_le_left ε (R - q 0)]

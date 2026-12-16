/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Inequalities.BoxMoments
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Inequalities

open MathlibExt.Analysis.Inequalities

private def weight : Bool × Bool → ℝ
  | (false, false) => -1
  | (true, true) => 3
  | _ => 2

-- Repeated middle weight, signed endpoints: at mass one the middle threshold
-- cuts the attainable interval down to [-2, 6]. Both extremes are included.
example (t : ℝ) :
    (∃ x : Bool × Bool → ℝ, (∀ i, |x i| ≤ 1) ∧ (∑ i, x i) = 1 ∧
      (∑ i, weight i * x i) = t) ↔ -2 ≤ t ∧ t ≤ 6 := by
  rw [exists_box_moments_iff weight (fun _ => 1) (fun _ => zero_le_one) 1 t]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Prod.forall, Bool.forall_bool,
    weight, abs_le]
  constructor
  · rintro h
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    repeat' first | constructor | linarith

-- Constant weights force a single moment even if some capacities vanish.
example {I : Type*} [Fintype I] [Nonempty I] (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (c s t : ℝ) :
    (∃ x : I → ℝ, (∀ i, |x i| ≤ b i) ∧ (∑ i, x i) = s ∧ (∑ i, c * x i) = t) ↔
      |s| ≤ (∑ i, b i) ∧ t = c * s := by
  rw [exists_box_moments_iff (fun _ => c) b hb s t]
  simp [sub_eq_zero]

end MathlibExtTest.Analysis.Inequalities

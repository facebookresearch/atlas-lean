/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TernaryErasureErrorCapacity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory Real Finset

-- With d=1/3 all three output probabilities are equal. Even a deterministic
-- input attains capacity, and every input law gives exactly zero nats.
example : let W := fun (x : Bool) (y : Option Bool) => match y with
      | none => (1/3:ℝ) | some b => if x = b then 1-2*(1/3) else 1/3
    let H := fun v : Option Bool → ℝ => ∑ y, negMulLog (v y)
    ∀ p ∈ Set.Icc (0:ℝ) 1, H (fun y => (1-p)*W false y+p*W true y) -
      ((1-p)*H (W false)+p*H (W true)) = 0 := by
  intro W H p hp
  have h := (ternary_erasure_error_capacity (1/3) ⟨by norm_num,by norm_num⟩).2.2 p hp
  have e := h.mpr (Or.inl rfl)
  have quarter : (1/3:ℝ)/(1-1/3) = 2⁻¹ := by norm_num
  rw [quarter,binEntropy_eq_log_two.mpr rfl,sub_self,mul_zero] at e
  exact e

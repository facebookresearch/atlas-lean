/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.MyersonPaymentStep

import Mathlib.Tactic

open MathlibExt.GameTheory.MechanismDesign

/-- One breakpoint: the allocation is `0` below `3` and `2` from `3` on. The Myerson
payment at bid `5` is `3 * 2 = 6`, and at bid `2` it is `0`. -/
example {Q : ℝ → ℝ} (hQ : ∀ t, 0 ≤ t → Q t = if (3 : ℝ) ≤ t then 2 else 0) :
    myersonPayment Q 5 = 6 ∧ myersonPayment Q 2 = 0 := by
  have hQ' : ∀ t, 0 ≤ t →
      Q t = 0 + ∑ _k : Fin 1, (if (3 : ℝ) ≤ t then 2 else 0) := by
    intro t ht
    rw [hQ t ht]
    norm_num
  constructor
  · rw [myersonPayment_eq_sum_of_step (ℓ := 1) 0 (fun _ => 3) (fun _ => 2)
      (fun _ => by norm_num) hQ' (b := 5) (by norm_num)]
    norm_num
  · rw [myersonPayment_eq_sum_of_step (ℓ := 1) 0 (fun _ => 3) (fun _ => 2)
      (fun _ => by norm_num) hQ' (b := 2) (by norm_num)]
    norm_num

#print axioms myersonPayment_eq_sum_of_step

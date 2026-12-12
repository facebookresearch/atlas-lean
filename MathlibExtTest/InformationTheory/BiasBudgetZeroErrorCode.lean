/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BiasBudgetZeroErrorCode

open InformationTheory

-- On five coordinates a total budget of 5/4 buys exactly two deterministic bits.
example : let possible := fun M : ℕ => ∃ (enc : Fin M → Fin 5 → Set.Icc (0:ℝ) 1)
      (dec : (Fin 5 → Bool) → Fin M),
      (∀ m, (∑ i, |(enc m i).val-1/2|) ≤ 5/4) ∧ ∀ m y,
        0 < (∏ i, if y i then (enc m i).val else 1-(enc m i).val) → dec y = m
    possible 4 ∧ ¬possible 5 := by
  intro possible
  have h := bias_budget_zero_error_code 5 (5/4) (by norm_num)
  have v : 2 ^ min 5 ⌊2*(5/4:ℝ)⌋₊ = (4:ℕ) := by
    have fl : ⌊2*(5/4:ℝ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num,by norm_num⟩
    rw [fl];decide
  rw [v] at h
  exact ⟨h.1, fun h5 => (by decide : ¬ (5:ℕ) ≤ 4) (h.2 h5)⟩

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SecondMRRWRate

/-!
# Tests for the second McEliece–Rodemich–Rumsey–Welch rate
-/

open InformationTheory

namespace MathlibExtTest.InformationTheory.SecondMRRWRate

-- The realized rate is the general infimum at the same `δ`.
example : (secondMRRWRate (1 / 4) (by norm_num) (by norm_num)).1 = mrrwRate (1 / 4) := rfl

-- Outside `0 < δ < 1 / 2`: at `δ = 0` the objective is `1` for every allowed `r`.
example : mrrwRate 0 = 1 := by
  have h : {t : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 - 2 * 0 ∧ t = mrrwObjective 0 r} = {1} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, -, -, rfl⟩
      simp [mrrwObjective]
    · rintro rfl
      exact ⟨0, le_rfl, by norm_num, by simp [mrrwObjective]⟩
  rw [mrrwRate, h, csInf_singleton]

-- At `δ = 1 / 2` only `r = 0` is allowed, and `1 + g(0) - g(1) = 1 + h(0) - h(1 / 2) = 0`.
example : mrrwRate (1 / 2) = 0 := by
  have hobj : mrrwObjective (1 / 2) 0 = 0 := by
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    norm_num [mrrwObjective, mrrwG]
    rw [one_div, Real.binEntropy_two_inv, div_self h2, sub_self]
  have h : {t : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 - 2 * (1 / 2) ∧ t = mrrwObjective (1 / 2) r} =
      {0} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr0, hr1, rfl⟩
      obtain rfl : r = 0 := le_antisymm (by linarith) hr0
      exact hobj
    · rintro rfl
      exact ⟨0, le_rfl, by norm_num, hobj.symm⟩
  rw [mrrwRate, h, csInf_singleton]

-- For `δ > 1 / 2` no `r` is allowed, and the infimum of the empty set is `0`.
example : mrrwRate 1 = 0 := by
  have h : {t : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 - 2 * 1 ∧ t = mrrwObjective 1 r} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨r, hr0, hr1, -⟩
    linarith
  rw [mrrwRate, h, Real.sInf_empty]

end MathlibExtTest.InformationTheory.SecondMRRWRate

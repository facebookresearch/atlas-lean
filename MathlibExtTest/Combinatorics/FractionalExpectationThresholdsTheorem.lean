/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.FractionalExpectationThresholdsTheorem

open Set unitInterval
open MathlibExt.Combinatorics.FractionalExpectationThresholdsWanted.FractionalExpectationThresholds

namespace MathlibExtTest.Combinatorics.FractionalExpectationThresholdsTheorem

-- Require both points of a two-point ground set: an upper set whose only minimal member has
-- size two.
private abbrev both : Set (Set Bool) := {univ}

private theorem isUpperSet_both : IsUpperSet both := fun A B hAB hA => by
  rw [show A = univ from hA] at hAB
  exact univ_subset_iff.mp hAB

private theorem l_both : l both = 2 := by
  classical
  let A : both := ⟨univ, rfl⟩
  have hm : IsMin A := fun B _ => by
    change (univ : Set Bool) ⊆ B.val
    rw [show B.val = univ from B.property]
  have hcard : A.val.ncard = 2 := by simp [A]
  apply le_antisymm
  · exact ciSup_le' fun B => ciSup_le' fun _ => by
      rw [show B.val = univ from B.property]; exact hcard.le
  · rw [← hcard]
    exact le_ciSup_of_le (Set.finite_range _).bddAbove A <|
      le_ciSup_of_le (Set.finite_range _).bddAbove hm le_rfl

-- The bound with the constant `K` at a family whose hypotheses hold.
example : (p_c both : ℝ) ≤ K * q_f both * Real.log (l both) :=
  p_c_le_K_mul_q_f_mul_log both isUpperSet_both (by rw [l_both])

-- The constant `K` is positive.
example : 0 < K := by
  unfold K
  positivity

-- The existential statement holds for families on types in `Type`.
example : ∃ C : ℝ, ∀ (X : Type) [Fintype X] (𝓕 : Set (Set X)),
    IsUpperSet 𝓕 → 2 ≤ l 𝓕 → (p_c 𝓕 : ℝ) ≤ C * q_f 𝓕 * Real.log (l 𝓕) :=
  theorem_1_1

end MathlibExtTest.Combinatorics.FractionalExpectationThresholdsTheorem

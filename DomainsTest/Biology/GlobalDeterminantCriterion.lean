/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.GlobalDeterminantCriterion

/-! # The zero count on a translation, and isolated zeros -/

namespace DomainsTest.GlobalDeterminantCriterion

open _root_.GlobalDeterminantCriterion Metric Set

/-- The translation `y ↦ y - p` of the plane meets the hypotheses of the zero count, with its
single zero `p`. -/
example (p : EuclideanSpace ℝ (Fin 2)) :
    ({p} : Finset (EuclideanSpace ℝ (Fin 2))).card = 1 := by
  have hτ : MapsTo (translate p) (closedBall p 1)ᶜ ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ :=
    fun y hy h => hy (by
      rw [show y = p by simpa [sub_eq_zero] using h]
      exact mem_closedBall_self zero_le_one)
  exact card_eq_one_of_Hs_map_eq p one_pos (translate p) {p}
    (fun y => by simp [sub_eq_zero])
    (fun z hz => by rw [Finset.mem_singleton.1 hz]; exact mem_ball_self one_pos) hτ hτ rfl
    (fun _ => ContinuousLinearMap.id ℝ _)
    (fun z _ => (hasFDerivAt_id z).sub_const p)
    (fun _ _ _ _ => ⟨ContinuousMap.const _ (ContinuousLinearMap.id ℝ _), rfl, rfl,
      fun _ => Function.injective_id⟩)

/-- The zero of `y ↦ 2 (y - p)` is isolated. -/
example (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ ε > 0, ∀ v, dist v p < ε → v ≠ p → (2 : ℝ) • (v - p) ≠ 0 := by
  refine exists_ne_zero_of_hasFDerivAt (A := (2 : ℝ) • ContinuousLinearMap.id ℝ _)
    (((hasFDerivAt_id p).sub_const p).const_smul (2 : ℝ)) (by simp) ?_
  intro a b h
  simpa using h

end DomainsTest.GlobalDeterminantCriterion

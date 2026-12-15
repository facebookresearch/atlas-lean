/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffPassGrundyOne
import MathlibExt.Combinatorics.WythoffPassPPositionsCorner
import MathlibExt.Combinatorics.WythoffPassPPositionsNear
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.WythoffPassPPositionsNearTest

-- Classical Grundy values, row `x < 10` and column `y < 15`, tabulated by taking the mex of the
-- predecessors in row-major order.
private def classicalGrid : Array (Array ℕ) := #[
    #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    #[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12],
    #[2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10, 14, 12, 13],
    #[3, 4, 5, 6, 2, 0, 1, 9, 10, 12, 8, 7, 15, 11, 16],
    #[4, 5, 3, 2, 7, 6, 9, 0, 1, 8, 13, 12, 11, 16, 15],
    #[5, 3, 4, 0, 6, 8, 10, 1, 2, 7, 12, 14, 9, 15, 17],
    #[6, 7, 8, 1, 9, 10, 3, 4, 5, 13, 0, 2, 16, 17, 18],
    #[7, 8, 6, 9, 0, 1, 4, 5, 3, 14, 15, 13, 17, 2, 10],
    #[8, 6, 7, 10, 1, 2, 5, 3, 4, 15, 16, 17, 18, 0, 9],
    #[9, 10, 11, 12, 8, 7, 13, 14, 15, 16, 17, 6, 19, 5, 1]]

private def expected (x y : ℕ) : ℕ :=
  (classicalGrid[x]?.getD #[])[y]?.getD 0

private def avoids (x y m : ℕ) : Prop :=
  (∀ u < x, expected u y ≠ m) ∧ (∀ v < y, expected x v ≠ m) ∧
    (∀ t < min x y + 1, 1 ≤ t → expected (x - t) (y - t) ≠ m)

private instance instDecidableAvoids (x y m : ℕ) : Decidable (avoids x y m) := by
  unfold avoids
  infer_instance

private theorem grid_certificate : ∀ (x : Fin 10) (y : Fin 15),
    avoids x y (expected x y) ∧ ∀ m < expected x y, ¬ avoids x y m := by
  decide +kernel

-- Transport the table through the public mex equation, not through the proof of the theorem.
private theorem grid_correct (x y : ℕ) (hx : x < 10) (hy : y < 15) :
    wythoffPassGrundy x y false = expected x y := by
  obtain ⟨hmiss, hlt⟩ := grid_certificate ⟨x, hx⟩ ⟨y, hy⟩
  change wythoffExtraMoveGrundy true x y false = _
  rw [wythoffExtraMoveGrundy_eq]
  trans sInf {m | avoids x y m}
  · congr 1
    ext m
    simp only [Set.mem_ofPred_eq, avoids, Bool.false_eq_true, false_implies, and_true]
    refine and_congr ?_ (and_congr ?_ ?_)
    · exact forall_congr' fun u => imp_congr_right fun hu => by
        rw [← grid_correct u y (by omega) hy]
    · exact forall_congr' fun v => imp_congr_right fun hv => by
        rw [← grid_correct x v hx (by omega)]
    · refine forall_congr' fun t => ?_
      have ht : t < min x y + 1 ↔ t ≤ x ∧ t ≤ y := by
        rw [Nat.lt_succ_iff, le_min_iff]
      rw [ht, and_imp]
      constructor
      · intro h htx hty ht₁
        rw [← grid_correct (x - t) (y - t) (by omega) (by omega)]
        exact h ht₁ htx hty
      · intro h ht₁ htx hty
        change wythoffPassGrundy (x - t) (y - t) false ≠ m
        rw [grid_correct (x - t) (y - t) (by omega) (by omega)]
        exact h htx hty ht₁
  · exact le_antisymm (Nat.sInf_le hmiss) (le_csInf ⟨_, hmiss⟩ fun m hm =>
      le_of_not_gt fun h => hlt m h hm)
termination_by x + y

-- In the corner: `(6, 7)` is a P-position with the pass available (the set `B`), so it lies near
-- a classical P-position, here `(4, 7)` at squared distance `4`.
example : ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
    (((6 : ℕ) : ℤ) - v) ^ 2 + (((7 : ℕ) : ℤ) - w) ^ 2 ≤ 20 := by
  refine wythoffPass_pPosition_near_wythoff_pPosition 6 7 ?_
  refine (wythoffPass_pPositions_le_eight 6 7 (by decide) (by decide)).2.1.mpr ?_
  rw [mem_wythoffPassSetB_iff]
  decide

example : wythoffPassGrundy 4 7 false = 0 := by
  rw [grid_correct 4 7 (by decide) (by decide)]
  decide

-- Away from the corner: `(9, 14)` has classical Grundy value `1`, so it is a P-position with the
-- pass available, and the theorem applies.
example : ∃ v w : ℕ, wythoffPassGrundy v w false = 0 ∧
    (((9 : ℕ) : ℤ) - v) ^ 2 + (((14 : ℕ) : ℤ) - w) ^ 2 ≤ 20 := by
  refine wythoffPass_pPosition_near_wythoff_pPosition 9 14 ?_
  refine (wythoffPassGrundy_true_eq_zero_iff 9 14 (Or.inl le_rfl)).mpr ?_
  rw [grid_correct 9 14 (by decide) (by decide)]
  decide

-- The conclusion is not automatic: every classical P-position of the table lies at squared
-- distance more than `20` from `(0, 10)`, the nearest being `(4, 7)` at squared distance `25`.
private theorem no_zero_near_zero_ten : ∀ (v : Fin 10) (w : Fin 15),
    expected v w = 0 → 20 < ((0 : ℤ) - (v : ℕ)) ^ 2 + ((10 : ℤ) - (w : ℕ)) ^ 2 := by
  decide +kernel

-- So the position `(0, 10)` with the pass available is not a P-position.
example : wythoffPassGrundy 0 10 true ≠ 0 := by
  intro h
  obtain ⟨v, w, hz, hd⟩ := wythoffPass_pPosition_near_wythoff_pPosition 0 10 h
  push_cast at hd
  have hv : v < 10 := by
    by_contra hc
    have : (10 : ℤ) ≤ v := by exact_mod_cast not_lt.mp hc
    nlinarith [sq_nonneg ((10 : ℤ) - w)]
  have hw : w < 15 := by
    by_contra hc
    have : (15 : ℤ) ≤ w := by exact_mod_cast not_lt.mp hc
    nlinarith [sq_nonneg ((0 : ℤ) - v)]
  rw [grid_correct v w hv hw] at hz
  exact absurd hd (not_le.mpr (no_zero_near_zero_ten ⟨v, hv⟩ ⟨w, hw⟩ hz))

end MetaMathlibExt.WythoffPassPPositionsNearTest

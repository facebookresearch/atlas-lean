/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs

namespace MetaMathlibExt.Complexity.NPComplete.StableModelExistence

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Algorithms.SAT.Horn (close)

private theorem accepts_encoding (P : StableModelExistenceInstance) :
    stableModelExistenceDec (bitEncode P) = true ↔ StableModelExistenceFeasible P := by
  simp [stableModelExistenceDec, bitDecode_bitEncode]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : stableModelExistenceDec [true] = false := by
  have h : bitDecode (α := StableModelExistenceInstance) [true] = none := rfl
  simp [stableModelExistenceDec, h]

/-- The reduct deletes a rule whose negated atom is in `M` and keeps the definite part of the
others, as the Horn clause `a ∨ ¬b₁ ∨ …`. -/
example : reduct [(0, [1], [2]), (3, [], [4])] {4} = [[(0, true), (1, false)]] := by decide

/-- The fact `a₀ ←` has the stable model `{0}`. -/
private theorem fact_stable : IsStableModel [(0, [], [])] {0} := by
  have hr : reduct [(0, [], [])] {0} = [[(0, true)]] := by decide
  unfold IsStableModel
  rw [hr, close.eq_1, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), close.eq_1,
    ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
  decide

example : stableModelExistenceDec (bitEncode ([(0, [], [])] : StableModelExistenceInstance)) =
    true :=
  (accepts_encoding _).2 ⟨_, fact_stable⟩

/-- The rule `a₀ ← not a₀` has no stable model, so the program is rejected. -/
example : ¬ StableModelExistenceFeasible [(0, [], [0])] := by
  rintro ⟨M, hM⟩
  unfold IsStableModel at hM
  by_cases h : 0 ∈ M
  · have hr : reduct [(0, [], [0])] M = [] := by simp [reduct, h]
    rw [hr, close.eq_1, ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at hM
    simp [← hM] at h
  · have hr : reduct [(0, [], [0])] M = [[(0, true)]] := by simp [reduct, h]
    rw [hr, close.eq_1, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), close.eq_1,
      ite_eq_left_of_eq_true _ _ (eq_true (by decide))] at hM
    simp only [← hM, Finset.empty_union] at h
    exact h (by decide)

end MetaMathlibExt.Complexity.NPComplete.StableModelExistence

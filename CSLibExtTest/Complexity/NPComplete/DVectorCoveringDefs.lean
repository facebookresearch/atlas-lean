/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DVectorCoveringDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.DVectorCovering

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : DVectorCoveringInstance) :
    dVectorCoveringDec (bitEncode i) = true ↔ WellFormed i ∧ DVectorCoveringFeasible i := by
  simp [dVectorCoveringDec, bitDecode_bitEncode]

/-- A component is a fraction `(numerator, denominator)`; a missing one reads as `0 / 1`. -/
example : component (1, [[(1, 2)]], 1) ⟨0, by decide⟩ 0 = 1 / 2 ∧
    component (1, [[(1, 2)]], 1) ⟨0, by decide⟩ 3 = 0 := by
  constructor <;> norm_num [component, toRat]

open Classical in
/-- One vector equal to `1` covers the unit vector on its own. -/
private theorem one_feasible :
    DVectorCoveringFeasible ((1, [[(1, 1)]], 1) : DVectorCoveringInstance) := by
  refine ⟨1, fun _ => 0, ?_⟩
  rw [Finset.filter_true_of_mem]
  · simp
  · intro s _ t ht
    rw [Finset.filter_true_of_mem (fun j _ => Subsingleton.elim _ _)]
    obtain rfl : t = 0 := by change t < 1 at ht; omega
    change (1 : ℚ) ≤ ∑ j : Fin 1, component (1, [[(1, 1)]], 1) j 0
    norm_num [component, toRat]

/-- The decision problem accepts the single vector `1`. -/
example : dVectorCoveringDec (bitEncode ((1, [[(1, 1)]], 1) : DVectorCoveringInstance)) = true := by
  have hw : WellFormed ((1, [[(1, 1)]], 1) : DVectorCoveringInstance) := by
    unfold WellFormed; decide
  simp [dVectorCoveringDec, bitDecode_bitEncode, hw, one_feasible]

open Classical in
/-- The only vector has component `1 / 2`, so no group covers, whatever the partition. -/
private theorem half_infeasible :
    ¬ DVectorCoveringFeasible ((1, [[(1, 2)]], 1) : DVectorCoveringInstance) := by
  rintro ⟨m, f, h⟩
  rw [Finset.filter_false_of_mem] at h
  · simp at h
  · intro s _ hc
    have h1 := hc 0 (by decide)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
      (fun j => f j = s) Finset.univ) (fun j _ _ => by
        simp only [component, toRat]
        positivity) (f := fun j => component (1, [[(1, 2)]], 1) j 0)
    change _ ≤ ∑ j : Fin 1, component (1, [[(1, 2)]], 1) j 0 at hle
    have hr : ∑ j : Fin 1, component (1, [[(1, 2)]], 1) j 0 = 1 / 2 := by
      norm_num [component, toRat]
    rw [hr] at hle
    exact absurd (h1.trans hle) (by norm_num)

/-- The decision problem rejects the well-formed half vector. -/
example : WellFormed ((1, [[(1, 2)]], 1) : DVectorCoveringInstance) ∧
    dVectorCoveringDec (bitEncode ((1, [[(1, 2)]], 1) : DVectorCoveringInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [dVectorCoveringDec, bitDecode_bitEncode, half_infeasible]

open Classical in
/-- In dimension `0` every group is a cover, even an empty one, so feasibility alone holds. -/
private theorem dim_zero_feasible :
    DVectorCoveringFeasible ((0, [], 1) : DVectorCoveringInstance) := by
  refine ⟨1, fun j => j.elim0, ?_⟩
  rw [Finset.filter_true_of_mem (fun s _ t ht => absurd ht (Nat.not_lt_zero _))]
  simp

/-- Well-formedness requires a positive dimension, so the decision problem rejects dimension `0`.
-/
example : ¬ WellFormed ((0, [], 1) : DVectorCoveringInstance) ∧
    dVectorCoveringDec (bitEncode ((0, [], 1) : DVectorCoveringInstance)) = false := by
  have hw : ¬ WellFormed ((0, [], 1) : DVectorCoveringInstance) := by unfold WellFormed; decide
  exact ⟨hw, by simp [dVectorCoveringDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a component above `1`, and the target `0`. -/
example : ¬ WellFormed ((1, [[(2, 1)]], 1) : DVectorCoveringInstance) ∧
    ¬ WellFormed ((1, [[(1, 1)]], 0) : DVectorCoveringInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : dVectorCoveringDec [true] = false := by
  have h : bitDecode (α := DVectorCoveringInstance) [true] = none := rfl
  simp [dVectorCoveringDec, h]

end MetaMathlibExt.Complexity.NPComplete.DVectorCovering

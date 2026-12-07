/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ModularityMaximizationDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.ModularityMaximization

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ModularityMaximizationInstance) :
    modularityMaximizationDec (bitEncode i) = true ↔
      WellFormed i ∧ ModularityMaximizationFeasible i := by
  simp [modularityMaximizationDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := ModularityMaximizationInstance

/-- One edge `{0, 1}` and the bound `K = (p - r) / q`. -/
private abbrev edge (p r q : ℕ) : Inst := (2, [(0, 1)], ((p, r), q))

/-- Every clustering of one edge has modularity at most `0`: `0` together, `-1/2` apart. -/
private theorem edge_modularity_le (p r q : ℕ) (c : ℕ → ℕ) : modularity (edge p r q) c ≤ 0 := by
  have hr : Finset.range 2 = {0, 1} := by decide
  unfold modularity
  simp only [hr, Finset.image_insert, Finset.image_singleton]
  by_cases h : c 1 = c 0
  · rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
    simp [degree, Finset.filter_insert, Finset.filter_singleton, h]
  · rw [Finset.sum_pair (Ne.symm h)]
    simp [degree, Finset.filter_insert, Finset.filter_singleton, h, Ne.symm h]

/-- Splitting the edge gives modularity `-1/2`. -/
example : modularity (edge 0 0 1) id = -1 / 2 := by
  have hr : Finset.range 2 = {0, 1} := by decide
  unfold modularity
  simp only [hr, Finset.image_insert, Finset.image_singleton, id]
  rw [Finset.sum_pair (by decide)]
  simp [degree, Finset.filter_insert, Finset.filter_singleton]
  norm_num

/-- One cluster has modularity `0`, meeting `K = 0`: accepted. -/
example : modularityMaximizationDec (bitEncode (edge 0 0 1)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun _ => 0, ?_⟩
  have hr : Finset.range 2 = {0, 1} := by decide
  unfold modularity
  simp [hr, degree, Finset.filter_insert, Finset.filter_singleton]

/-- No clustering of one edge reaches `K = 1/2`. -/
private theorem half_infeasible : ¬ ModularityMaximizationFeasible (edge 1 0 2) := by
  rintro ⟨c, h⟩
  have := edge_modularity_le 1 0 2 c
  norm_num at h
  linarith

/-- The decision problem rejects the well-formed edge with `K = 1/2`. -/
example : WellFormed (edge 1 0 2) ∧ modularityMaximizationDec (bitEncode (edge 1 0 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases h : modularityMaximizationDec (bitEncode (edge 1 0 2))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 half_infeasible

/-- The bound is a signed fraction: `K = (0 - 1) / 2` is met by splitting the edge too. -/
example : ModularityMaximizationFeasible (edge 0 1 2) := ⟨id, by
  have hr : Finset.range 2 = {0, 1} := by decide
  unfold modularity
  simp only [hr, Finset.image_insert, Finset.image_singleton, id]
  rw [Finset.sum_pair (by decide)]
  simp [degree, Finset.filter_insert, Finset.filter_singleton]
  norm_num⟩

/-- A graph without edges is malformed, although its modularity reads as `0 ≥ 0`. -/
example : ModularityMaximizationFeasible ((2, [], ((0, 0), 1))) ∧
    ¬ WellFormed ((2, [], ((0, 0), 1)) : Inst) :=
  ⟨⟨fun _ => 0, by simp [modularity, degree]⟩, by unfold WellFormed; decide⟩

/-- A zero denominator is malformed, although `K` then reads as `0`. -/
example : ModularityMaximizationFeasible (edge 5 0 0) ∧ ¬ WellFormed (edge 5 0 0) := by
  refine ⟨⟨fun _ => 0, ?_⟩, by unfold WellFormed; decide⟩
  have hr : Finset.range 2 = {0, 1} := by decide
  unfold modularity
  simp [hr, degree, Finset.filter_insert, Finset.filter_singleton]

/-- A self-loop and an edge listed in both directions are malformed. -/
example : ¬ WellFormed ((1, [(0, 0)], ((0, 0), 1)) : Inst) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], ((0, 0), 1)) : Inst) := by
  constructor <;> unfold WellFormed <;> decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : modularityMaximizationDec [true] = false := by
  have h : bitDecode (α := ModularityMaximizationInstance) [true] = none := rfl
  simp [modularityMaximizationDec, h]

end MetaMathlibExt.Complexity.NPComplete.ModularityMaximization

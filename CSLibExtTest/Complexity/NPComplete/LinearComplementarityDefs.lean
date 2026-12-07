/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LinearComplementarityDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.LinearComplementarity

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : LinearComplementarityInstance) :
    linearComplementarityDec (bitEncode i) = true ↔
      WellFormed i ∧ LinearComplementarityFeasible i := by
  simp [linearComplementarityDec, bitDecode_bitEncode]

/-- One variable, `M = (m)` and `q = (q₀)`, each integer as a pair. -/
private abbrev oneVar (m q₀ : ℕ × ℕ) : LinearComplementarityInstance := (1, [[m]], [q₀])

/-- `M = (1)`, `q = (-1)`: `z = 1` gives `w = 0` and `z w = 0`. -/
private theorem one_feasible : LinearComplementarityFeasible (oneVar (1, 0) (0, 1)) := by
  refine ⟨fun _ => 1, fun _ => by norm_num, fun r => ?_, ?_⟩
  · simp [slack, entry, qEntry]
  · simp [slack, entry, qEntry]

/-- `M = (0)`, `q = (-1)`: `w = -1` for every `z`. -/
private theorem zero_infeasible : ¬ LinearComplementarityFeasible (oneVar (0, 0) (0, 1)) := by
  rintro ⟨z, -, hw, -⟩
  have h := hw 0
  simp [slack, entry, qEntry] at h
  norm_num at h

/-- The decision problem accepts the encoding of `oneVar (1, 0) (0, 1)`. -/
example : linearComplementarityDec (bitEncode (oneVar (1, 0) (0, 1))) = true := by
  have hw : WellFormed (oneVar (1, 0) (0, 1)) := by unfold WellFormed; decide
  simp [linearComplementarityDec, bitDecode_bitEncode, hw, one_feasible]

/-- It rejects the encoding of the well-formed instance `oneVar (0, 0) (0, 1)`. -/
example : WellFormed (oneVar (0, 0) (0, 1)) ∧
    linearComplementarityDec (bitEncode (oneVar (0, 0) (0, 1))) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [linearComplementarityDec, bitDecode_bitEncode, zero_infeasible]

/-- Convention: the pair `(p, q)` stands for `p - q`. -/
example : qEntry (oneVar (0, 0) (2, 5)) 0 = -3 := by simp [qEntry]; norm_num

/-- Convention: a missing entry of `q` reads as `0` (`getD`), so with `q = ()` the feasibility
predicate alone accepts `z = 0`, which `WellFormed` rejects. -/
example : LinearComplementarityFeasible (1, [[(0, 0)]], []) ∧
    ¬ WellFormed ((1, [[(0, 0)]], []) : LinearComplementarityInstance) ∧
    linearComplementarityDec (bitEncode ((1, [[(0, 0)]], []) : LinearComplementarityInstance)) =
      false := by
  have hw : ¬ WellFormed ((1, [[(0, 0)]], []) : LinearComplementarityInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, fun _ => le_rfl, fun r => by simp [slack, entry, qEntry],
    by simp [slack, entry, qEntry]⟩, hw, ?_⟩
  simp [linearComplementarityDec, bitDecode_bitEncode, hw]

/-- Malformed: a row of length `2` with `n = 1`. -/
example : ¬ WellFormed ((1, [[(0, 0), (0, 0)]], [(0, 0)]) : LinearComplementarityInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : linearComplementarityDec [true] = false := by
  have h : bitDecode (α := LinearComplementarityInstance) [true] = none := rfl
  simp [linearComplementarityDec, h]

end MetaMathlibExt.Complexity.NPComplete.LinearComplementarity

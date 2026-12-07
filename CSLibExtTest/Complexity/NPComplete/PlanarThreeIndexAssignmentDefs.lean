/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarThreeIndexAssignmentDefs

namespace MetaMathlibExt.Complexity.NPComplete.PlanarThreeIndexAssignment

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PlanarThreeIndexAssignmentInstance) :
    planarThreeIndexAssignmentDec (bitEncode i) = true ↔ WellFormed i ∧ PlanarThreeIndexAssignmentFeasible i := by
  simp [planarThreeIndexAssignmentDec, bitDecode_bitEncode]

/-- Size `1`, the one cost `c`, and the bound `B`, each integer as a pair `(p, q)`. -/
private abbrev one (c B : ℕ × ℕ) : PlanarThreeIndexAssignmentInstance := (1, [c], B)

/-- On size `1` the only Latin square is `L = 0`, costing `c₀₀₀`. -/
private theorem one_iff (l : List (ℕ × ℕ)) (B : ℕ × ℕ) :
    PlanarThreeIndexAssignmentFeasible ((1, l, B) : PlanarThreeIndexAssignmentInstance) ↔
      ((l.getD 0 (0, 0)).1 : ℤ) - (l.getD 0 (0, 0)).2 ≤ (B.1 : ℤ) - B.2 := by
  constructor
  · rintro ⟨L, -, -, h⟩
    simpa [cost] using h
  · intro h
    exact ⟨fun _ _ => 0, fun _ a b _ => Subsingleton.elim a b,
      fun _ a b _ => Subsingleton.elim a b, by simpa [cost] using h⟩

/-- The decision problem accepts cost `0` with bound `0`. -/
example : planarThreeIndexAssignmentDec (bitEncode (one (0, 0) (0, 0))) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, (one_iff _ _).2 (by simp)⟩

/-- It rejects cost `5` with bound `0`, a well-formed instance. -/
example : WellFormed (one (5, 0) (0, 0)) ∧
    planarThreeIndexAssignmentDec (bitEncode (one (5, 0) (0, 0))) = false := by
  have h : ¬ PlanarThreeIndexAssignmentFeasible (one (5, 0) (0, 0)) := fun h => by
    have := (one_iff _ _).1 h
    simp at this
  exact ⟨by unfold WellFormed; decide, by
    simp [planarThreeIndexAssignmentDec, bitDecode_bitEncode, h]⟩

/-- It rejects a missing cost: `cost` reads it as `0`, so the instance is feasible, and only the
length check rejects it. -/
example : PlanarThreeIndexAssignmentFeasible ((1, [], (0, 0)) :
      PlanarThreeIndexAssignmentInstance) ∧
    planarThreeIndexAssignmentDec (bitEncode ((1, [], (0, 0)) :
      PlanarThreeIndexAssignmentInstance)) = false := by
  have hw : ¬ WellFormed ((1, [], (0, 0)) : PlanarThreeIndexAssignmentInstance) := by
    unfold WellFormed; decide
  exact ⟨(one_iff _ _).2 (by simp), by
    simp [planarThreeIndexAssignmentDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: size `0`. -/
example : ¬ WellFormed ((0, [], (0, 0)) : PlanarThreeIndexAssignmentInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : planarThreeIndexAssignmentDec [true] = false := by
  have h : bitDecode (α := PlanarThreeIndexAssignmentInstance) [true] = none := rfl
  simp [planarThreeIndexAssignmentDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarThreeIndexAssignment

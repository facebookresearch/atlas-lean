/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumLengthGeneratorSequenceDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MinimumLengthGeneratorSequenceInstance) :
    minimumLengthGeneratorSequenceDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumLengthGeneratorSequenceFeasible i := by
  simp [minimumLengthGeneratorSequenceDec, bitDecode_bitEncode]

/-- The swap of `0` and `1` as the only generator, target `P`, and `K = 1` in unary. -/
private abbrev swapInst : MinimumLengthGeneratorSequenceInstance := (2, [[1, 0]], [1, 0], [true])

/-- The cycle `0 ↦ 1 ↦ 2 ↦ 0` as the only generator, its square as the target, and `K` in
unary. -/
private abbrev cycleInst (K : List Bool) : MinimumLengthGeneratorSequenceInstance :=
  (3, [[1, 2, 0]], [2, 0, 1], K)

/-- One application of the swap is the target. -/
private theorem swap_feasible : MinimumLengthGeneratorSequenceFeasible swapInst :=
  ⟨[0], by decide, by decide, by decide⟩

/-- The square of the cycle needs two generators: the empty product is the identity and one
generator is the cycle itself. -/
private theorem cycle_infeasible :
    ¬ MinimumLengthGeneratorSequenceFeasible (cycleInst [true]) := by
  rintro ⟨w, hl, hj, hx⟩
  rcases w with _ | ⟨j, _ | ⟨j', w⟩⟩
  · exact absurd (hx 0 (by decide)) (by decide)
  · have hj0 : j = 0 := by
      have := hj j (by simp)
      simp at this
      omega
    subst hj0
    exact absurd (hx 0 (by decide)) (by decide)
  · simp at hl

/-- The cycle instance is well formed: two applications of the cycle give the target. -/
private theorem cycle_wellFormed : WellFormed (cycleInst [true]) :=
  ⟨by decide, by decide, ⟨[0, 0], by decide, by decide⟩, by decide, by decide⟩

/-- The decision problem accepts the encoding of `swapInst`. -/
example : minimumLengthGeneratorSequenceDec (bitEncode swapInst) = true := by
  have hw : WellFormed swapInst := ⟨by decide, by decide, ⟨[0], by decide, by decide⟩,
    by decide, by decide⟩
  simp [minimumLengthGeneratorSequenceDec, bitDecode_bitEncode, hw, swap_feasible]

/-- It rejects the encoding of the well-formed instance `cycleInst [true]`. -/
example : WellFormed (cycleInst [true]) ∧
    minimumLengthGeneratorSequenceDec (bitEncode (cycleInst [true])) = false :=
  ⟨cycle_wellFormed, by
    simp [minimumLengthGeneratorSequenceDec, bitDecode_bitEncode, cycle_infeasible]⟩

/-- With `K = 2` the cycle instance is accepted. -/
example : MinimumLengthGeneratorSequenceFeasible (cycleInst [true, true]) :=
  ⟨[0, 0], by decide, by decide, by decide⟩

/-- `apply` reads any list: `[0, 0]` sends both `0` and `1` to `0`, and fixes `5`. -/
example : apply [0, 0] 0 = 0 ∧ apply [0, 0] 1 = 0 ∧ apply [0, 0] 5 = 5 := by decide

/-- Malformed: the generator and target `[0, 0]` are not permutations. The feasibility predicate
alone accepts the instance. -/
example : MinimumLengthGeneratorSequenceFeasible (2, [[0, 0]], [0, 0], [true]) ∧
    ¬ WellFormed ((2, [[0, 0]], [0, 0], [true]) : MinimumLengthGeneratorSequenceInstance) ∧
    minimumLengthGeneratorSequenceDec
      (bitEncode ((2, [[0, 0]], [0, 0], [true]) : MinimumLengthGeneratorSequenceInstance)) =
      false := by
  have hw : ¬ WellFormed ((2, [[0, 0]], [0, 0], [true]) : MinimumLengthGeneratorSequenceInstance) :=
    fun h => absurd (h.1 _ (List.mem_singleton_self _)) (by decide)
  exact ⟨⟨[0], by decide, by decide, by decide⟩, hw,
    by simp [minimumLengthGeneratorSequenceDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: `K` must be written in unary with `true` digits. -/
example : ¬ WellFormed (cycleInst [false]) ∧ ¬ WellFormed (cycleInst []) :=
  ⟨fun h => absurd (h.2.2.2.2 false (by simp)) (by decide), fun h => h.2.2.2.1 rfl⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumLengthGeneratorSequenceDec [true] = false := by
  have h : bitDecode (α := MinimumLengthGeneratorSequenceInstance) [true] = none := rfl
  simp [minimumLengthGeneratorSequenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence

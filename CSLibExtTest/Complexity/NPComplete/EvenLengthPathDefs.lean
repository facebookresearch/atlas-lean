/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EvenLengthPathDefs

namespace MetaMathlibExt.Complexity.NPComplete.EvenLengthPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EvenLengthPathInstance) :
    evenLengthPathDec (bitEncode i) = true ↔ WellFormed i ∧ EvenLengthPathFeasible i := by
  simp [evenLengthPathDec, bitDecode_bitEncode]

/-- The path `0 → 1 → 2` from `s = 0` to `t = 2`. -/
private abbrev two : EvenLengthPathInstance := (3, [(0, 1), (1, 2)], 0, 2)

/-- The arc `0 → 1` from `s = 0` to `t = 1`. -/
private abbrev one : EvenLengthPathInstance := (2, [(0, 1)], 0, 1)

/-- `[0, 1, 2]` is a path with two arcs. -/
private theorem two_feasible : EvenLengthPathFeasible two :=
  ⟨0, 2, rfl, rfl, [0, 1, 2],
    ⟨show List.IsChain (fun u v : Fin 3 => ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)]) [0, 1, 2]
      by decide, by simp, rfl, rfl⟩, by decide, by decide⟩

/-- A path from `0` to `1` on two vertices is `[0, 1]`, with one arc: odd. -/
private theorem one_infeasible : ¬ EvenLengthPathFeasible one := by
  rintro ⟨s, t, hs, ht, p, ⟨-, hne, hh, hl⟩, hnd, hev⟩
  have hlen : p.length ≤ 2 := by simpa using hnd.length_le_card
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact hne rfl
  · simp only [List.head_cons, List.getLast_singleton] at hh hl
    subst hh hl
    dsimp only [one] at hs ht
    omega
  · simp at hev
  · simp at hlen

/-- The decision problem accepts the encoding of `two`. -/
example : evenLengthPathDec (bitEncode two) = true := by
  have hw : WellFormed two := by unfold WellFormed; decide
  simp [evenLengthPathDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of the well-formed instance `one`. -/
example : WellFormed one ∧ evenLengthPathDec (bitEncode one) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [evenLengthPathDec, bitDecode_bitEncode, one_infeasible]

/-- The one-vertex path from `s = t` has no arc, an even number. -/
example : EvenLengthPathFeasible (1, [], 0, 0) :=
  ⟨0, 0, rfl, rfl, [0], ⟨List.isChain_singleton _, by simp, rfl, rfl⟩, by decide, by decide⟩

/-- Malformed: a loop at `0`. The one-vertex path still works, so the feasibility predicate
alone accepts the instance. -/
example : EvenLengthPathFeasible (1, [(0, 0)], 0, 0) ∧
    ¬ WellFormed ((1, [(0, 0)], 0, 0) : EvenLengthPathInstance) :=
  ⟨⟨0, 0, rfl, rfl, [0], ⟨List.isChain_singleton _, by simp, rfl, rfl⟩, by decide, by decide⟩,
    by unfold WellFormed; decide⟩

/-- Malformed: a repeated arc, an arc to the vertex `5`, and the terminal `t = 5`. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 0, 1) : EvenLengthPathInstance) ∧
    ¬ WellFormed ((2, [(0, 5)], 0, 1) : EvenLengthPathInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0, 5) : EvenLengthPathInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : evenLengthPathDec [true] = false := by
  have h : bitDecode (α := EvenLengthPathInstance) [true] = none := rfl
  simp [evenLengthPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.EvenLengthPath

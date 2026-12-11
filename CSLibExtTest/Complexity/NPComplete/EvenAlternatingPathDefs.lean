/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EvenAlternatingPathDefs

namespace MetaMathlibExt.Complexity.NPComplete.EvenAlternatingPath

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EvenAlternatingPathInstance) :
    evenAlternatingPathDec (bitEncode i) = true ↔ WellFormed i ∧ EvenAlternatingPathFeasible i := by
  simp [evenAlternatingPathDec, bitDecode_bitEncode]

/-- The path `0 → 1 → 2` from `0` to `2` with the red arcs `red`. -/
private abbrev line (red : List (ℕ × ℕ)) : EvenAlternatingPathInstance :=
  ((3, [(0, 1), (1, 2)], 0, 2), red)

/-- With `0 → 1` red and `1 → 2` not, `[0, 1, 2]` alternates. -/
private theorem red_feasible : EvenAlternatingPathFeasible (line [(0, 1)]) := by
  refine ⟨0, 2, rfl, rfl, [0, 1, 2],
    ⟨show List.IsChain (fun u v : Fin 3 => ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)]) [0, 1, 2]
      by decide, by simp, rfl, rfl⟩, by decide, by decide, ?_⟩
  unfold IsRed
  decide

/-- With no red arc no two consecutive arcs alternate, and the only path with one arc would need
the arc `0 → 2`. -/
private theorem plain_infeasible : ¬ EvenAlternatingPathFeasible (line []) := by
  rintro ⟨s, t, hs, ht, p, ⟨hc, hne, hh, hl⟩, -, -, halt⟩
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact hne rfl
  · simp only [List.head_cons, List.getLast_singleton] at hh hl
    subst hh hl
    dsimp only [line] at hs ht
    omega
  · simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at hh hl
    subst hh hl
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
    change ((a : ℕ), (b : ℕ)) ∈ [(0, 1), (1, 2)] at hc
    dsimp only [line] at hs ht
    simp [hs, ht] at hc
  · simp [IsRed, List.isChain_cons_cons] at halt

/-- `line [(0, 1)]` is well formed. -/
private theorem red_wellFormed : WellFormed (line [(0, 1)]) := by
  unfold WellFormed EvenLengthPath.WellFormed; decide

/-- The decision problem accepts the encoding of `line [(0, 1)]`. -/
example : evenAlternatingPathDec (bitEncode (line [(0, 1)])) = true := by
  simp [evenAlternatingPathDec, bitDecode_bitEncode, red_wellFormed, red_feasible]

/-- The restriction: `line []` is a well-formed EVEN LENGTH PATH instance with the even path
`[0, 1, 2]`, but without alternation this problem rejects it. -/
example : WellFormed (line []) ∧ EvenLengthPath.EvenLengthPathFeasible (line []).1 ∧
    evenAlternatingPathDec (bitEncode (line [])) = false := by
  refine ⟨by unfold WellFormed EvenLengthPath.WellFormed; decide,
    ⟨0, 2, rfl, rfl, [0, 1, 2],
      ⟨show List.IsChain (fun u v : Fin 3 => ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)]) [0, 1, 2]
        by decide, by simp, rfl, rfl⟩, by decide, by decide⟩, ?_⟩
  simp [evenAlternatingPathDec, bitDecode_bitEncode, plain_infeasible]

/-- Malformed: the red pair `2 → 0` is not an arc. The path still alternates, so the
feasibility predicate alone accepts the instance. -/
example : EvenAlternatingPathFeasible (line [(0, 1), (2, 0)]) ∧
    ¬ WellFormed (line [(0, 1), (2, 0)]) := by
  refine ⟨⟨0, 2, rfl, rfl, [0, 1, 2],
    ⟨show List.IsChain (fun u v : Fin 3 => ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)]) [0, 1, 2]
      by decide, by simp, rfl, rfl⟩, by decide, by decide, ?_⟩, ?_⟩
  · unfold IsRed; decide
  · unfold WellFormed EvenLengthPath.WellFormed; decide

/-- Malformed: a red arc listed twice. -/
example : ¬ WellFormed (line [(0, 1), (0, 1)]) := by
  unfold WellFormed EvenLengthPath.WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : evenAlternatingPathDec [true] = false := by
  have h : bitDecode (α := EvenAlternatingPathInstance) [true] = none := rfl
  simp [evenAlternatingPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.EvenAlternatingPath

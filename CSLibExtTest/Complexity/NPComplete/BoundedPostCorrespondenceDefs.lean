/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BoundedPostCorrespondenceDefs

namespace MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Decidability.Post (Domino IsSolution)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BoundedPostCorrespondenceInstance) :
    boundedPostCorrespondenceDec (bitEncode i) = true ↔ WellFormed i ∧ BoundedPostCorrespondenceFeasible i := by
  simp [boundedPostCorrespondenceDec, bitDecode_bitEncode]

/-- One domino `([0], [0])` over a one-letter alphabet, with bound `1`. -/
private abbrev same : BoundedPostCorrespondenceInstance := (1, [([0], [0])], 1)

/-- One domino `([0], [0, 0])`, with bound `1`. -/
private abbrev longer : BoundedPostCorrespondenceInstance := (1, [([0], [0, 0])], 1)

/-- The domino `([0], [0])` alone is a solution. -/
private theorem same_feasible : BoundedPostCorrespondenceFeasible same :=
  ⟨[([0], [0])], ⟨by simp, by simp, by simp [Cslib.Decidability.Post.top,
    Cslib.Decidability.Post.bottom]⟩, le_rfl⟩

/-- A solution of at most one domino is `([0], [0, 0])` alone, whose two words differ. -/
private theorem longer_not_feasible : ¬ BoundedPostCorrespondenceFeasible longer := by
  rintro ⟨s, ⟨hne, hmem, htb⟩, hlen⟩
  match s, hne, hmem, htb, hlen with
  | [d], _, hmem, htb, _ =>
    have hd : d = ([0], [0, 0]) := by simpa using hmem d (by simp)
    subst hd
    simp [Cslib.Decidability.Post.top, Cslib.Decidability.Post.bottom] at htb
  | _ :: _ :: _, _, _, _, hlen => simp at hlen

/-- The decision problem accepts the domino `([0], [0])` with bound `1`. -/
example : boundedPostCorrespondenceDec (bitEncode same) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, same_feasible⟩

/-- It rejects the domino `([0], [0, 0])` with bound `1`, a well-formed instance. -/
example : WellFormed longer ∧ boundedPostCorrespondenceDec (bitEncode longer) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [boundedPostCorrespondenceDec, bitDecode_bitEncode, longer_not_feasible]⟩

/-- It rejects a malformed feasible instance: the domino `([1], [1])` solves alone, and only the
alphabet bound rejects the letter `1`. -/
example :
    BoundedPostCorrespondenceFeasible ((1, [([1], [1])], 1) : BoundedPostCorrespondenceInstance) ∧
    boundedPostCorrespondenceDec
      (bitEncode ((1, [([1], [1])], 1) : BoundedPostCorrespondenceInstance)) = false := by
  have hw : ¬ WellFormed ((1, [([1], [1])], 1) : BoundedPostCorrespondenceInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[([1], [1])], ⟨by simp, by simp, by simp [Cslib.Decidability.Post.top,
    Cslib.Decidability.Post.bottom]⟩, le_rfl⟩, by
    simp [boundedPostCorrespondenceDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `2` exceeds the one domino. -/
example : ¬ WellFormed ((1, [([0], [0])], 2) : BoundedPostCorrespondenceInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : boundedPostCorrespondenceDec [true] = false := by
  have h : bitDecode (α := BoundedPostCorrespondenceInstance) [true] = none := rfl
  simp [boundedPostCorrespondenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence

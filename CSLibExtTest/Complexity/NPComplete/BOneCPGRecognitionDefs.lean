/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BOneCPGRecognitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open CliqueBOneVPG (BendPath pathPoints)
open PartitionIntoCliquesBZeroCPG (double)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BOneCPGRecognitionInstance) :
    bOneCPGRecognitionDec (bitEncode i) = true ↔ WellFormed i ∧ BOneCPGRecognitionFeasible i := by
  simp [bOneCPGRecognitionDec, bitDecode_bitEncode]

/-- A path from `(0, 0)` to `(1, 0)` with its corner at `(1, 0)` has at most one bend. -/
private theorem oneBend : IsOneBendPath ((0, 0), (1, 0), (1, 0)) := by
  unfold IsOneBendPath; decide

/-- A path that starts where it ends is not a one-bend path. -/
example : ¬ IsOneBendPath ((0, 0), (1, 0), (0, 0)) := by
  unfold IsOneBendPath; decide

/-- One vertex is the B₁-CPG graph of a single one-bend path. -/
example :
    bOneCPGRecognitionDec (bitEncode ((1, []) : BOneCPGRecognitionInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide,
    fun _ => ((0, 0), (1, 0), (1, 0)), fun _ => oneBend,
    fun u v h => absurd (Subsingleton.elim u v) h, fun u v h => absurd (Subsingleton.elim u v) h⟩

/-- An edge listed in both orientations, and a self-loop, are malformed. -/
example :
    bOneCPGRecognitionDec
        (bitEncode ((2, [(0, 1), (1, 0)]) : BOneCPGRecognitionInstance)) = false ∧
      ¬ WellFormed ((2, [(1, 1)]) : BOneCPGRecognitionInstance) := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : BOneCPGRecognitionInstance) := by
    unfold WellFormed; decide
  exact ⟨by simp [bOneCPGRecognitionDec, bitDecode_bitEncode, hw], by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : bOneCPGRecognitionDec [true] = false := by
  have h : bitDecode (α := BOneCPGRecognitionInstance) [true] = none := rfl
  simp [bOneCPGRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition

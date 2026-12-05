/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BookThicknessTwoDefs

namespace MetaMathlibExt.Complexity.NPComplete.BookThicknessTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BookThicknessTwoInstance) :
    bookThicknessTwoDec (bitEncode i) = true ↔ WellFormed i ∧ BookThicknessTwoFeasible i := by
  simp [bookThicknessTwoDec, bitDecode_bitEncode]

/-- Every graph on three vertices has a two-page book embedding, with every edge on page `0`: a
crossing needs four distinct spine positions. -/
private theorem feasible_three (es : List (ℕ × ℕ)) : BookThicknessTwoFeasible (3, es) := by
  refine ⟨Fin.val, Fin.val_injective, fun _ => 0, fun _ _ h => ?_⟩
  obtain ⟨v, w, x, y, -, -, -, -, -, -, h⟩ := h
  have := v.isLt
  have := y.isLt
  omega

/-- The decision problem accepts the path `0 - 1 - 2`. -/
example : bookThicknessTwoDec (bitEncode ((3, [(0, 1), (1, 2)]) : BookThicknessTwoInstance)) =
    true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, feasible_three _⟩

/-- An edge listed in both orientations is malformed, although its graph, a single edge, has a
two-page book embedding. -/
example :
    BookThicknessTwoFeasible ((3, [(0, 1), (1, 0)]) : BookThicknessTwoInstance) ∧
      bookThicknessTwoDec (bitEncode ((3, [(0, 1), (1, 0)]) : BookThicknessTwoInstance)) =
        false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 0)]) : BookThicknessTwoInstance) := by
    unfold WellFormed; decide
  refine ⟨feasible_three _, ?_⟩
  simp [bookThicknessTwoDec, bitDecode_bitEncode, hw]

/-- An endpoint out of range makes an instance malformed. -/
example : ¬ WellFormed ((3, [(0, 3)]) : BookThicknessTwoInstance) := by
  unfold WellFormed; decide

/-- A self-loop makes an instance malformed. -/
example : ¬ WellFormed ((3, [(1, 1)]) : BookThicknessTwoInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : bookThicknessTwoDec [true] = false := by
  have h : bitDecode (α := BookThicknessTwoInstance) [true] = none := rfl
  simp [bookThicknessTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.BookThicknessTwo

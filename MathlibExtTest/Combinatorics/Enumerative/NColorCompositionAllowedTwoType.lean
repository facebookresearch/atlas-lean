/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.Enumerative.NColorCompositionAllowedTwoType
import Init.Data.List.SplitOn.Lemmas

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

example (n : ℕ) : Nonempty (ColorCompAllowed 2 (n + 2) ≃ TwoTypeComp n) :=
  nonempty_equiv_colorCompAllowed_two_twoTypeComp n

-- The empty word has one empty run, corresponding to the single part (2, 2).
private def emptyWord : TwoTypeComp 0 := ⟨[], by decide⟩
private def emptyRunPart : ColorCompAllowed 2 2 := ⟨[(2, 2)], by decide⟩

example : (twoTypeEquiv 0 emptyRunPart).val = [] := by decide
example : ((twoTypeEquiv 0).symm emptyWord).val = [(2, 2)] := by
  change (([] : List (Fin 3)).splitOn 2).map segmentPart = _
  rw [List.splitOn_nil]
  rfl

-- Hopkins and Wang, Figure 7: two adjacent dimers and a final dimer leave empty runs.
private def figureWord : TwoTypeComp 10 := ⟨[0, 2, 2, 1, 0, 1, 2], by decide⟩
private def figureParts : ColorCompAllowed 2 12 := ⟨[(3, 2), (2, 2), (5, 3), (2, 2)], by decide⟩

example : (twoTypeEquiv 10 figureParts).val = [0, 2, 2, 1, 0, 1, 2] := by decide
example : ((twoTypeEquiv 10).symm figureWord).val = [(3, 2), (2, 2), (5, 3), (2, 2)] := by
  change (([0, 2, 2, 1, 0, 1, 2] : List (Fin 3)).splitOn 2).map segmentPart = _
  simp +decide [List.splitOn_cons_eq_ite_modifyHead, segmentPart]

-- A leading dimer also leaves an empty run.
example : ((twoTypeEquiv 4).symm ⟨[2, 1, 0], by decide⟩).val = [(2, 2), (4, 3)] := by
  change (([2, 1, 0] : List (Fin 3)).splitOn 2).map segmentPart = _
  simp +decide [List.splitOn_cons_eq_ite_modifyHead, segmentPart]

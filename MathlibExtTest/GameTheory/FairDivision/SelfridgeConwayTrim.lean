/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.SelfridgeConwayTrim
public import MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts
import Mathlib.Tactic.NormNum

/-!
# Tests for trimming the largest piece

The cake is cut into `[0, 1/3]`, `(1/3, 2/3]`, `(2/3, 1]` (`thirds`, the `unif` trisection).

* **Strict case.** `rightHalf` values the pieces at `0`, `1/3`, `2/3`. Its only largest piece is
  the last; the runner-up value is `1/3`, so it trims `(2/3, 1]` at `5/6`, keeping `(2/3, 5/6]`
  and setting aside the trimmings `(5/6, 1]`. The trimmed piece is worth `1/3` to it, the
  trimmings `1/3`, and the trimmings are worth `1/6` to `unif`; nothing is lost.
* **Tie boundary.** `unif` values all three pieces at `1/3`. Every piece is largest, the runner-up
  value equals it, and there is no trim: the trim point is the right end and the trimmings are
  empty, for every named piece.
-/

@[expose] public section

open MeasureTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb
open MathlibExt.GameTheory.FairDivision.SelfridgeConway
open MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayCuts

namespace MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayTrim

/-- The cake cut into thirds. -/
noncomputable def thirds : ThreePieces :=
  ⟨true, 0, 1 / 3, 2 / 3, 1⟩

theorem trisection_unif_cake : trisection unif true 0 1 = thirds :=
  unif_trisection_cake.1

theorem thirds_isOrdered : thirds.IsOrdered := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [thirds]

theorem pieceValues_rightHalf_thirds : pieceValues rightHalf thirds = ![0, 1 / 3, 2 / 3] := by
  funext m
  rw [pieceValues_eq]
  fin_cases m
  · change rightHalf.eval 0 (1 / 3) = 0
    rw [rightHalf_eval le_rfl (by norm_num) (by norm_num)]
    norm_num
  · change rightHalf.eval (1 / 3) (2 / 3) = 1 / 3
    rw [rightHalf_eval (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · change rightHalf.eval (2 / 3) 1 = 2 / 3
    rw [rightHalf_eval (by norm_num) (by norm_num) le_rfl]
    norm_num

theorem pieceValues_unif_thirds : pieceValues unif thirds = fun _ => 1 / 3 := by
  funext m
  rw [← trisection_unif_cake]
  exact measureReal_trisection_cake unif m

/-- Only the last piece is largest for `rightHalf`. -/
theorem isLargest_rightHalf_thirds (k : Fin 3) :
    IsLargest (pieceValues rightHalf thirds) k ↔ k = 2 := by
  rw [pieceValues_rightHalf_thirds]
  constructor
  · intro h
    have h2 := h 2
    fin_cases k
    · norm_num at h2
    · norm_num at h2
    · rfl
  · rintro rfl m
    fin_cases m <;> norm_num

theorem runnerUp_rightHalf_thirds : runnerUp (pieceValues rightHalf thirds) 2 = 1 / 3 := by
  rw [pieceValues_rightHalf_thirds]
  norm_num [runnerUp]

/-- **Strict case.** `rightHalf` trims its largest piece `(2/3, 1]` at `5/6`. -/
theorem trimPoint_rightHalf_thirds : trimPoint rightHalf thirds 2 = 5 / 6 := by
  unfold trimPoint
  rw [runnerUp_rightHalf_thirds, ite_eq_left (by rw [pieceValues_rightHalf_thirds]; norm_num)]
  change cutFrom rightHalf (2 / 3) (1 / 3) = 5 / 6
  rw [rightHalf_cutFrom_of_half_le (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem trimmed_rightHalf_thirds :
    trimmedPiece thirds 2 (trimPoint rightHalf thirds 2) 2 = Ioc (2 / 3) (5 / 6) ∧
      trimmings thirds 2 (trimPoint rightHalf thirds 2) = Ioc (5 / 6) 1 := by
  rw [trimPoint_rightHalf_thirds, trimmedPiece_self]
  exact ⟨rfl, rfl⟩

/-- The trimmed piece and the trimmings are each worth `1/3` to the trimmer; the trimmings are
worth `1/6` to `unif`, and the trimmed piece plus the trimmings is the untrimmed piece. -/
theorem values_trim_rightHalf_thirds :
    rightHalf.measure.real (Ioc (2 / 3) (5 / 6)) = 1 / 3 ∧
      rightHalf.measure.real (Ioc (5 / 6) 1) = 1 / 3 ∧
      unif.measure.real (Ioc (5 / 6) 1) = 1 / 6 ∧
      unif.measure.real (Ioc (2 / 3) (5 / 6)) + unif.measure.real (Ioc (5 / 6) 1) =
        unif.measure.real (thirds.piece 2) := by
  have hz := trimmed_rightHalf_thirds
  have hmem := trimPoint_mem rightHalf thirds_isOrdered le_rfl le_rfl
    ((isLargest_rightHalf_thirds 2).mpr rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change rightHalf.eval (2 / 3) (5 / 6) = 1 / 3
    rw [rightHalf_eval (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · change rightHalf.eval (5 / 6) 1 = 1 / 3
    rw [rightHalf_eval (by norm_num) (by norm_num) le_rfl]
    norm_num
  · change unif.eval (5 / 6) 1 = 1 / 6
    rw [unif_eval (by norm_num) (by norm_num) le_rfl]
    norm_num
  · rw [← hz.1, ← hz.2]
    exact measureReal_trimmedPiece_add_trimmings unif hmem.1 hmem.2

/-- **The trimmed pieces and the trimmings partition the cake.** -/
theorem iUnion_trim_rightHalf_thirds :
    (⋃ m, trimmedPiece thirds 2 (trimPoint rightHalf thirds 2) m) ∪
      trimmings thirds 2 (trimPoint rightHalf thirds 2) = Icc 0 1 := by
  have hmem := trimPoint_mem rightHalf thirds_isOrdered le_rfl le_rfl
    ((isLargest_rightHalf_thirds 2).mpr rfl)
  exact iUnion_trimmedPiece_union_trimmings thirds_isOrdered hmem.1 hmem.2

/-- **Tie boundary.** For `unif` every piece is largest and ties with the runner-up, so there is
no trim and no trimmings, whichever piece is named. -/
theorem no_trim_unif_thirds (k : Fin 3) :
    IsLargest (pieceValues unif thirds) k ∧
      ¬ runnerUp (pieceValues unif thirds) k < pieceValues unif thirds k ∧
      trimPoint unif thirds k = thirds.right k ∧
      trimmings thirds k (trimPoint unif thirds k) = ∅ ∧
      trimmedPiece thirds k (trimPoint unif thirds k) = thirds.piece := by
  have hk : IsLargest (pieceValues unif thirds) k := by
    rw [pieceValues_unif_thirds]
    exact fun _ => le_rfl
  have hn : ¬ runnerUp (pieceValues unif thirds) k < pieceValues unif thirds k := by
    rw [pieceValues_unif_thirds]
    simp [runnerUp]
  exact ⟨hk, hn, trimPoint_of_not_lt unif thirds k hn,
    trimmings_eq_empty_of_not_lt unif thirds k hn,
    trimmedPiece_eq_piece_of_not_lt unif thirds k hn⟩

end MathlibExtTest.GameTheory.FairDivision.SelfridgeConwayTrim

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CappedNim
import Mathlib.Tactic

/-! # Short heaps, wrapped residues, frozen heaps, and labeled reply counts -/

open Finset MetaMathlibExt.SpragueGrundy MathlibExt.GameTheory.CappedNim

namespace MathlibExtTest.GameTheory.CappedNim

-- From 12, removing four changes residue 2 to the larger residue 8. Starting instead
-- with only two chips has the identical xor score but makes this removal unaffordable.
example : score (fun _ => 9) (![9,10,11,12] : Fin 4 → ℕ) =
    score (fun _ => 9) ![9,10,11,2] ∧
    eligible (fun _ => 9) (![9,10,11,12] : Fin 4 → ℕ) = {0,3} ∧
    eligible (fun _ => 9) (![9,10,11,2] : Fin 4 → ℕ) = {0} := by decide

-- With three unit heaps, the three winning removals count separately even though they
-- leave indistinguishable multisets of heap sizes.
example : {m : Fin 3 × ℕ | m.2 ∈ Icc 1 1 ∧
    IsP (game (fun _ => 1) (fun _ => 1))
      (Function.update (fun _ => 1) m.1 (1-m.2))}.ncard = 3 := by
  have h := (all_winning_removals (n := 3) (fun _ => 1) (fun _ => 1)).2
  have count : (eligible (n := 3) (fun _ => 1) (fun _ => 1)).card = 3 := by decide
  exact h.trans count

-- The cap-zero pile cannot move, no matter how many chips it contains. The two actual
-- piles here also illustrate that xor-to-zero targets can exceed a small pile's modulus.
example : eligible (![0,1,5] : Fin 3 → ℕ) ![8,1,4] = {2} := by decide

example : IsP (game (n := 0) (fun _ => 0) (fun _ => 0)) (fun _ => 0) := by
  rw [losing_iff]; rfl

-- The source's requested two-heap classification distinguishes (14,10) from (14,11).
example : IsP (game ![4,5] ![14,10]) ![14,10] ∧ ¬ IsP (game ![4,5] ![14,11]) ![14,11] := by
  exact ⟨(textbook_openings.2.2 ..).mpr (by decide), fun h =>
    (by decide : 14 % 5 ≠ 11 % 6) ((textbook_openings.2.2 ..).mp h)⟩

end MathlibExtTest.GameTheory.CappedNim

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.CoalitionalGames.SwingCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Clients of the swing certificate on `[2^60 + 1; 2^60, 2^60, 1]`, with
kernel-checked certificate runs. -/

open Finset
open Cslib.Algorithms.Lean.CoalitionalGames
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.WeightedVoting

namespace Cslib.Algorithms.Lean.CoalitionalGames.SwingCertificateTests

#check @swingCheck
#check @exists_swingCheck_iff
#check @swingCheck_time_le
#check @selectedWeight_ret_le
#check @exists_sublist_otherWeights_iff
#check @otherWeights_eq_eraseIdx

/-! ### The other weights delete a position, not a value -/

/-- Dropping index `2` of `[2, 5, 2]` deletes that position: the result is `[2, 5]`. -/
example : otherWeights [2, 5, 2] ⟨2, by decide⟩ = [2, 5] := by decide

/-- Deleting the first entry equal to `2` would give `[5, 2]` instead; `otherWeights` does not. -/
example : otherWeights [2, 5, 2] ⟨2, by decide⟩ ≠ [5, 2] := by decide

/-- Dropping index `0` of `[2, 5, 2]` gives `[5, 2]`. -/
example : otherWeights [2, 5, 2] ⟨0, by decide⟩ = [5, 2] := by decide

/-- The sublist sums of `otherWeights [2, 5, 2] 2 = [2, 5]` are coalition weights without player
`2`: `7` comes from players `{0, 1}`. -/
example : ∃ S : Finset (Fin 3), (⟨2, by decide⟩ : Fin 3) ∉ S ∧
    ∑ j ∈ S, ([2, 5, 2] : List ℕ).get j = 7 :=
  (exists_sublist_otherWeights_iff [2, 5, 2] ⟨2, by decide⟩ 7).1 ⟨[2, 5], by decide, rfl⟩

/-! ### `[2^60 + 1; 2^60, 2^60, 1]` -/

/-- The weights `2^60, 2^60, 1`. -/
def ex1 : List ℕ := [2 ^ 60, 2 ^ 60, 1]

/-- Player 3 (index 2) has the swing `{1}`: a kernel-checked certificate. -/
example : (swingCheck ex1 (2 ^ 60 + 1) ⟨2, by decide⟩ fun j => decide (j.val = 0)).ret = true := by
  decide +kernel

/-- Player 1 has the swing `{2}`. -/
example : (swingCheck ex1 (2 ^ 60 + 1) ⟨0, by decide⟩ fun j => decide (j.val = 1)).ret = true := by
  decide +kernel

/-- So every player has positive power, by the certificate theorem. -/
example (i : Fin ex1.length) :
    0 < shapleyFormula (weightedGame ex1.get (2 ^ 60 + 1) (by norm_num)) i := by
  refine (exists_swingCheck_iff ex1 _ (by norm_num) i).1 ?_
  fin_cases i
  · exact ⟨fun j => decide (j.val = 1), by decide +kernel⟩
  · exact ⟨fun j => decide (j.val = 0), by decide +kernel⟩
  · exact ⟨fun j => decide (j.val = 0), by decide +kernel⟩

/-- A wrong certificate is rejected: `{1, 2}` already wins without player 3. -/
example : (swingCheck ex1 (2 ^ 60 + 1) ⟨2, by decide⟩ fun j => decide (j.val ≤ 1)).ret = false := by
  decide +kernel

/-- Counted events on the accepting path: `3` bit reads, `1` index comparison for the set bit,
`1` addition for the selected weight, the comparison `w(S) < q`, then the addition `w(S) + wᵢ`
and the comparison with `q`: `8`. -/
example : (swingCheck ex1 (2 ^ 60 + 1) ⟨2, by decide⟩ fun j => decide (j.val = 0)).time = 8 := by
  decide +kernel

/-- Counted events on the rejecting path `w(S) ≥ q`: `3` bit reads, `2` index comparisons, `2`
additions and the comparison `w(S) < q`, which fails, so the final addition and comparison are
not made: `8`, not `10`. -/
example : (swingCheck ex1 (2 ^ 60 + 1) ⟨2, by decide⟩ fun j => decide (j.val ≤ 1)).time = 8 := by
  decide +kernel

example : (swingCheck ex1 (2 ^ 60 + 1) ⟨2, by decide⟩ fun j => decide (j.val ≤ 1)).time =
    3 + 2 + 2 + 1 := by
  rw [swingCheck_time, ite_eq_right (by decide +kernel)]
  decide +kernel

/-- A certificate that selects only `i` itself: one bit set, its index comparison finds `i`, no
addition; `w(∅) = 0 < q`, then the final addition and comparison reject: `7`. -/
example : (swingCheck ex1 (2 ^ 60 + 1) ⟨2, by decide⟩ fun j => decide (j.val = 2)).time = 7 := by
  decide +kernel

example : (swingCheck ex1 (2 ^ 60 + 1) ⟨2, by decide⟩ fun j => decide (j.val = 2)).ret = false := by
  decide +kernel

end Cslib.Algorithms.Lean.CoalitionalGames.SwingCertificateTests

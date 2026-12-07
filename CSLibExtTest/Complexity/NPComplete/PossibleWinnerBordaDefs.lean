/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PossibleWinnerBordaDefs
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : PossibleWinnerBordaInstance) :
    possibleWinnerBordaDec (bitEncode i) = true ↔
      WellFormed i ∧ PossibleWinnerBordaFeasible i := by
  simp [possibleWinnerBordaDec, bitDecode_bitEncode]

/-- Two alternatives `0, 1`, one voter with the pairs `O`, and the alternative `0`. -/
private abbrev one (O : List (ℕ × ℕ)) : PossibleWinnerBordaInstance := ([0, 1], [O], 0)

/-- The rankings of two alternatives. -/
private theorem perms_two : ∀ l ∈ ([0, 1] : List ℕ).permutations', l = [0, 1] ∨ l = [1, 0] := by
  decide

private theorem one_wellFormed (O : List (ℕ × ℕ)) (hO : O = [] ∨ O = [(1, 0)]) :
    WellFormed (one O) := by
  refine ⟨by simp, by simp, ?_, fun v => ?_⟩
  · rcases hO with rfl | rfl <;> simp
  · fin_cases v
    rcases hO with rfl | rfl
    · refine { irrefl := fun a h => ?_, trans := fun a b c h _ => ?_ } <;> simp [Pref] at h
    · refine { irrefl := fun a h => ?_, trans := fun a b c h1 h2 => ?_ }
      · simp [Pref] at h; omega
      · simp [Pref] at h1 h2; omega

/-- With no constraint the voter ranks `0` first, and `0` wins by `1` to `0`. -/
private theorem free_wins : PossibleWinnerBordaFeasible (one []) :=
  ⟨fun _ => [0, 1], fun _ => List.Perm.refl _, fun v a b h => by simp [Pref] at h,
    by unfold bordaScore; decide⟩

/-- The voter ranks `1` above `0`, so `1` gets the point and `0` cannot win. -/
private theorem forced_loses : ¬ PossibleWinnerBordaFeasible (one [(1, 0)]) := by
  rintro ⟨P, hperm, hpref, hwin⟩
  have hp := hpref 0 1 0 (by simp [Pref])
  rcases perms_two _ (List.mem_permutations'.mpr (hperm 0)) with h | h
  · rw [h] at hp
    exact absurd hp (by decide)
  · have hP : P = fun _ => [1, 0] := funext fun v => by fin_cases v; exact h
    subst hP
    have := hwin 1 (by decide) (by decide)
    revert this
    unfold bordaScore
    decide

/-- The decision problem accepts the unconstrained instance. -/
example : possibleWinnerBordaDec (bitEncode (one [])) = true :=
  (dec_bitEncode _).2 ⟨one_wellFormed _ (Or.inl rfl), free_wins⟩

/-- It rejects the well-formed instance in which the voter ranks `1` above `0`. -/
example : WellFormed (one [(1, 0)]) ∧ possibleWinnerBordaDec (bitEncode (one [(1, 0)])) = false :=
  ⟨one_wellFormed _ (Or.inr rfl), by
    simp [possibleWinnerBordaDec, bitDecode_bitEncode, forced_loses]⟩

/-- Malformed: the alternative `0` listed twice, with which `0` wins unopposed. -/
example : PossibleWinnerBordaFeasible ([0, 0], [[]], 0) ∧
    ¬ WellFormed (([0, 0], [[]], 0) : PossibleWinnerBordaInstance) :=
  ⟨⟨fun _ => [0, 0], fun _ => List.Perm.refl _, fun v a b h => by simp [Pref] at h,
    fun a ha hne => absurd (by simpa using ha) hne⟩, fun h => absurd h.1 (by decide)⟩

/-- Malformed: a pair naming the alternative `2`, which is not in the list. -/
example : ¬ WellFormed (one [(2, 0)]) :=
  fun h => absurd (h.2.2.1 [(2, 0)] (by simp) (2, 0) (by simp)).1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : possibleWinnerBordaDec [true] = false := by
  have h : bitDecode (α := PossibleWinnerBordaInstance) [true] = none := rfl
  simp [possibleWinnerBordaDec, h]

end MetaMathlibExt.Complexity.NPComplete.PossibleWinnerBorda

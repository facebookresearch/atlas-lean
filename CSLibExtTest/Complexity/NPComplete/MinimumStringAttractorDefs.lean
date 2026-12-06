/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumStringAttractorDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : MinimumStringAttractorInstance) :
    minimumStringAttractorDec (bitEncode i) = true ↔
      MinimumStringAttractorFeasible i := by
  simp [minimumStringAttractorDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MinimumStringAttractorInstance

/-- `T[1..2]` of `567` is `67`; a pair with `j < i` gives the empty word. -/
example : substring [5, 6, 7] 1 2 = [6, 7] ∧ substring [5, 6, 7] 2 1 = [] := by decide

/-- The string `00` with bound `1`. -/
private abbrev yes : MinimumStringAttractorInstance := ([0, 0], 1)

/-- The string `01` with bound `1`. -/
private abbrev no : MinimumStringAttractorInstance := ([0, 1], 1)

/-- `{0}` attracts every substring of `00`: both `0` and `00` occur starting at `0`. -/
private theorem yes_attractor : IsStringAttractor [0, 0] {0} := by
  refine ⟨by decide, fun i j hij hj => ?_⟩
  change j < 2 at hj
  interval_cases j
  · obtain rfl : i = 0 := by omega
    exact ⟨0, 0, le_rfl, by decide, rfl, 0, by simp, le_rfl, le_rfl⟩
  · interval_cases i
    · exact ⟨0, 1, by decide, by decide, rfl, 0, by simp, le_rfl, by decide⟩
    · exact ⟨0, 0, le_rfl, by decide, rfl, 0, by simp, le_rfl, le_rfl⟩

/-- The decision problem accepts `yes`. -/
example : minimumStringAttractorDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨_, yes_attractor, by decide⟩

/-- In `01` the letter `0` occurs only at `0` and `1` only at `1`, so an attractor holds both
positions. -/
private theorem no_infeasible : ¬ MinimumStringAttractorFeasible no := by
  rintro ⟨Γ, ⟨-, h⟩, hcard⟩
  have occ : ∀ k < 2, ∀ j' < 2, ∀ i' < 2, i' ≤ j' →
      substring [0, 1] i' j' = substring [0, 1] k k → i' = k ∧ j' = k := by
    intro k hk j' hj i' hi hij hs
    interval_cases k <;> interval_cases j' <;> interval_cases i' <;> simp_all [substring]
  have mem : ∀ k < 2, k ∈ Γ := by
    intro k hk
    obtain ⟨i', j', hij, hj, hs, x, hx, h1, h2⟩ := h k k le_rfl hk
    change j' < 2 at hj
    obtain ⟨hi', hj'⟩ := occ k hk j' hj i' (by omega) hij hs
    have : x = k := by omega
    subst this
    exact hx
  have hsub : ({0, 1} : Finset ℕ) ⊆ Γ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem 0 (by decide)
    · exact mem 1 (by decide)
  have := Finset.card_le_card hsub
  change _ ≤ 1 at hcard
  simp at this
  omega

/-- It rejects `no`. -/
example : minimumStringAttractorDec (bitEncode no) = false := by
  simp [minimumStringAttractorDec, bitDecode_bitEncode, no_infeasible]

/-- The empty string has the empty attractor, so it is accepted with bound `0`; there is no
well-formedness condition. -/
example : minimumStringAttractorDec (bitEncode (([], 0) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨∅, ⟨by simp, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩, le_rfl⟩

/-- Positions of an attractor lie inside the string. -/
example : ¬ IsStringAttractor [0] {5} := fun h => absurd (h.1 5 (by simp)) (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumStringAttractorDec [true] = false := by
  have h : bitDecode (α := MinimumStringAttractorInstance) [true] = none := rfl
  simp [minimumStringAttractorDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.RandomizedMarkingPaging

/-!
# Randomized marking paging tests

Check the joint masses of two different evictions with a phase reset and without one,
including a zero-mass marked victim and a mismatched event and successor. Also check
legality of a positive-mass outcome and the exact point masses of the deterministic branches.
-/

namespace Cslib.Algorithms.Lean.Online.RandomizedMarkingPaging

open Cslib.Algorithms.Lean.OfflineCaching Cslib.Algorithms.Lean.Online.MarkingPaging
open scoped ENNReal

private abbrev state (k : ℕ) (c : List ℕ) (m : Finset ℕ) (hn : c.Nodup) (hl : c.length ≤ k)
    (hm : ∀ q ∈ m, q ∈ c) : MarkState ℕ k :=
  ⟨⟨c, hn, hl⟩, m, hm⟩

private abbrev allMarked : MarkState ℕ 2 :=
  state 2 [1, 2] {1, 2} (by decide) (by decide) (by decide)

private abbrev afterResetOne : MarkState ℕ 2 :=
  state 2 [4, 2] {4} (by decide) (by decide) (by decide)

private abbrev afterResetTwo : MarkState ℕ 2 :=
  state 2 [4, 1] {4} (by decide) (by decide) (by decide)

private abbrev partlyMarked : MarkState ℕ 3 :=
  state 3 [1, 2, 3] {1} (by decide) (by decide) (by decide)

private abbrev afterEvictTwo : MarkState ℕ 3 :=
  state 3 [4, 1, 3] {1, 4} (by decide) (by decide) (by decide)

private abbrev afterEvictThree : MarkState ℕ 3 :=
  state 3 [4, 1, 2] {1, 4} (by decide) (by decide) (by decide)

private theorem reset_mass_one :
    randomizedMarkStep allMarked 4 (.miss 4 (some 1), afterResetOne) = (2 : ℝ≥0∞)⁻¹ := by
  rw [randomizedMarkStep_apply_of_full_miss _ (by decide) (by decide) (by decide),
    ite_eq_left ⟨1, by decide, rfl, rfl, by decide⟩,
    show (eligibleVictims allMarked).card = 2 by decide, Nat.cast_ofNat]

example : randomizedMarkStep allMarked 4 (.miss 4 (some 2), afterResetTwo) = (2 : ℝ≥0∞)⁻¹ := by
  rw [randomizedMarkStep_apply_of_full_miss _ (by decide) (by decide) (by decide),
    ite_eq_left ⟨2, by decide, rfl, rfl, by decide⟩,
    show (eligibleVictims allMarked).card = 2 by decide, Nat.cast_ofNat]

example : (cacheLTS 2).Tr [1, 2] (.miss 4 (some 1)) [4, 2] := by
  have hs : (.miss 4 (some 1), afterResetOne) ∈ (randomizedMarkStep allMarked 4).support := by
    rw [PMF.mem_support_iff, reset_mass_one]
    simp
  exact (randomizedMarkStep_tr allMarked 4 hs).2

example : randomizedMarkStep partlyMarked 4 (.miss 4 (some 2), afterEvictTwo) = (2 : ℝ≥0∞)⁻¹ := by
  rw [randomizedMarkStep_apply_of_full_miss _ (by decide) (by decide) (by decide),
    ite_eq_left ⟨2, by decide, rfl, rfl, by decide⟩,
    show (eligibleVictims partlyMarked).card = 2 by decide, Nat.cast_ofNat]

example : randomizedMarkStep partlyMarked 4 (.miss 4 (some 3), afterEvictThree) = (2 : ℝ≥0∞)⁻¹ := by
  rw [randomizedMarkStep_apply_of_full_miss _ (by decide) (by decide) (by decide),
    ite_eq_left ⟨3, by decide, rfl, rfl, by decide⟩,
    show (eligibleVictims partlyMarked).card = 2 by decide, Nat.cast_ofNat]

-- The old mark on `1` excludes it from eviction, even in an otherwise plausible successor.
example : randomizedMarkStep partlyMarked 4 (.miss 4 (some 1),
    state 3 [4, 2, 3] {4} (by decide) (by decide) (by decide)) = 0 := by
  rw [randomizedMarkStep_apply_of_full_miss _ (by decide) (by decide) (by decide)]
  apply ite_eq_right
  rintro ⟨v, hv, he, _, _⟩
  have h : v = 1 := by simpa using he.symm
  exact (by decide : 1 ∉ eligibleVictims partlyMarked) (h ▸ hv)

-- Both victims are eligible, but the successor must correspond to the reported victim.
example : randomizedMarkStep allMarked 4 (.miss 4 (some 1), afterResetTwo) = 0 := by
  rw [randomizedMarkStep_apply_of_full_miss _ (by decide) (by decide) (by decide)]
  apply ite_eq_right
  rintro ⟨v, _, he, hc, _⟩
  have h : v = 1 := by simpa using he.symm
  subst v
  exact (by decide : ([4, 1] : List ℕ) ≠ [4, 2]) hc

-- A full-cache hit marks a new page or keeps the existing marks; no page moves.
example : randomizedMarkStep partlyMarked 2 = PMF.pure (.hit 2,
    state 3 [1, 2, 3] {2, 1} (by decide) (by decide) (by decide)) := by
  rw [randomizedMarkStep_of_hit _ (by decide)]
  rfl

example : randomizedMarkStep allMarked 1 = PMF.pure (.hit 1, allMarked) := by
  rw [randomizedMarkStep_of_hit _ (by decide)]
  rfl

example : randomizedMarkStep (state 3 [1, 2] {1, 2} (by decide) (by decide) (by decide)) 4 =
    PMF.pure (.miss 4 none, state 3 [4, 1, 2] {4, 1, 2} (by decide) (by decide) (by decide)) := by
  rw [randomizedMarkStep_of_room _ (by decide) (by decide)]
  rfl

example : randomizedMarkStep (MarkState.empty : MarkState ℕ 0) 4 =
    PMF.pure (.miss 4 none, MarkState.empty) :=
  randomizedMarkStep_of_zero _ _

end Cslib.Algorithms.Lean.Online.RandomizedMarkingPaging

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.EndheredPatterns
import Mathlib.Data.Fin.VecNotation

/-! # Tests for endhered patterns in perfect matchings -/

namespace MetaMathlibExt.Endhered

private abbrev inc (p : ℕ) := Equiv.refl (Fin p)
private abbrev dec (p : ℕ) := Fin.revPerm (n := p)

-- In three concentric arcs the two nested pairs overlap. The rightmost endpoint counts.
private def nested : Matching 3 := ⟨Fin.rev, by decide +kernel⟩

-- The empty pattern has no position, even when the two proposed starts coincide.
example : ¬OccursAt nested (inc 0) 0 0 ∧ occurrences nested (inc 0) = 0 := by decide +kernel

example {n : ℕ} (M : Matching n) (π : Equiv.Perm (Fin 0)) :
    (∀ i j, ¬OccursAt M π i j) ∧ occurrences M π = 0 := by
  simp [occurrences, OccursAt]

-- At every length, a positive count means at least one pair of blocks realizes the pattern.
example {n p : ℕ} (M : Matching n) (π : Equiv.Perm (Fin p)) :
    0 < occurrences M π ↔ ∃ i j, OccursAt M π i j := by
  simp [occurrences, Finset.card_pos, Finset.Nonempty]

example : occurrences nested (dec 2) = 2 ∧ occurrences nested (inc 2) = 0 ∧
    occurrences nested (dec 3) = 1 ∧ occurrences nested (inc 1) = 3 := by decide +kernel

-- This increasing pair has consecutive blocks separated by a whole additional chord.
private def separated : Matching 3 := ⟨![4, 5, 3, 2, 0, 1], by decide +kernel⟩

example : OccursAt separated (inc 2) 0 4 ∧ occurrences separated (inc 2) = 1 ∧
    occurrences separated (dec 2) = 0 := by decide +kernel

-- Crossing arcs whose left endpoints are not consecutive do not give a 12 occurrence.
private def gap : Matching 3 := ⟨![3, 5, 4, 0, 2, 1], by decide +kernel⟩

example : occurrences gap (inc 2) = 0 := by decide +kernel

-- A non-self-inverse pattern distinguishes the two permutation conventions: the partners
-- at right offsets 0,1,2 are the left offsets 1,2,0, respectively.
private def cyclePattern : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def cyclic : Matching 3 := ⟨![5, 3, 4, 1, 2, 0], by decide +kernel⟩

example : OccursAt cyclic cyclePattern 0 3 ∧ ¬OccursAt cyclic cyclePattern.symm 0 3 := by
  decide +kernel

-- Of the three matchings on four vertices one is nested, one crossing, and one neither.
example : jointCount 2 (dec 2) (inc 2) 1 0 = 1 ∧ jointCount 2 (dec 2) (inc 2) 0 1 = 1 ∧
    jointCount 2 (dec 2) (inc 2) 0 0 = 1 := by decide +kernel

-- These kernel-checked finite fibers also exercise the signed lower and upper boundaries.
example : count 0 (dec 2) 0 = 1 ∧ count 1 (dec 2) 0 = 1 ∧ count 1 (dec 2) 1 = 0 ∧
    count 2 (dec 2) 0 = 2 ∧ count 2 (dec 2) 1 = 1 ∧ count 2 (dec 2) (-1) = 0 ∧
    count 2 (dec 2) 2 = 0 := by decide +kernel

end MetaMathlibExt.Endhered

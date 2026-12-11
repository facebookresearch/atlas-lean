/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.AbelianSandpile

/-!
# Tests for the abelian property of sandpiles on ℤ³

Two instances of `Cslib.AbelianSandpileWanted.sandpile_abelian_property_wanted`.
The empty configuration needs no toppling, so its odometer vanishes. A single pile of six
chips at the origin topples exactly once: the one-step sequence that topples the origin is
legal and complete, so the odometer is one at the origin and zero elsewhere. The second
instance is non-degenerate: the odometer is not identically zero.
-/

namespace CSLibExtTest.TheoryOfComputation.AbelianSandpile

open Cslib.AbelianSandpileWanted

/-- The empty configuration has odometer zero. -/
example : sandpileOdometer (fun _ => 0) = fun _ => 0 := by
  have hleg : IsLegalSequence (fun _ => 0) (.finite []) := trivial
  have hcomp : IsCompleteSequence (fun _ => 0) (.finite []) := by
    intro k _ w hw
    simp [IsUnstable, applyTopplings] at hw
  have h := (sandpile_abelian_property_wanted (fun _ => 0)).2 _ hleg hcomp
  rw [← h]
  funext v
  simp [topplingCount, countTopplings]

/-- Six chips at the origin. -/
private def pile : SandpileConfig := fun v => if v = 0 then 6 else 0

/-- Every vertex holds at most one chip once the origin has toppled. -/
private theorem topple_pile_le (w : SandpileVertex) : topple pile 0 w ≤ 1 := by
  unfold topple pile
  split_ifs <;> omega

/-- A pile of six chips at the origin topples exactly once, at the origin. -/
example : sandpileOdometer pile = fun v => if v = 0 then 1 else 0 := by
  have hleg : IsLegalSequence pile (.finite [0]) := by
    refine ⟨?_, trivial⟩
    simp [IsUnstable, pile]
  have hcomp : IsCompleteSequence pile (.finite [0]) := by
    intro k hk w hw
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simp only [List.take_zero, applyTopplings, IsUnstable, pile] at hw
      split_ifs at hw with hw0
      · simp [hw0]
      · omega
    · simp only [List.take_succ_cons, List.take_zero, applyTopplings, IsUnstable] at hw
      have := topple_pile_le w
      omega
  have h := (sandpile_abelian_property_wanted pile).2 _ hleg hcomp
  rw [← h]
  funext v
  by_cases hv : v = 0
  · subst hv
    simp [topplingCount, countTopplings]
  · simp [topplingCount, countTopplings, hv, Ne.symm hv]

end CSLibExtTest.TheoryOfComputation.AbelianSandpile

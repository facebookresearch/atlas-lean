/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.TypedDyckMinimumCutOrbit
public meta import CSLibExt.Computability.Languages.TypedDyckMinimumCutOrbit

open DyckOrbit Cslib.ChomskySchutzenbergerWanted
private def w : List (Fin 2 × Bool) := [(0,true),(0,false),(1,true),(1,false)]
example : IsDyckWord w := IsDyckWord.append (.wrap .nil) (.wrap .nil)
#guard height w == 0
#guard height (w.take 3) == 1
example : (cuts w).card=2 := by
  have g : IsDyckWord (w.rotate 0) := by
    rw [List.rotate_zero]; exact IsDyckWord.append (.wrap .nil) (.wrap .nil)
  have h := ((minimumCuts w).2.2 0 (by decide) (by decide)).2
  rw [h,ite_eq_left g]; trans ({0,2} : Finset Nat).card
  · congr 1; ext i; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,
      Finset.mem_singleton]; change (i < 4 ∧ _ ) ↔ i=0 ∨ i=2
    by_cases b : i < 4
    · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> decide
    · simp [b]; omega
  · decide
private def mismatch : List (Fin 2 × Bool) := [(0,true),(1,false)]
#guard height mismatch == 0

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.MealyHiddenPairHomingHorizon
public meta import CSLibExt.Computability.Automata.MealyHiddenPairHomingHorizon

open HomingLag
private def δ (q : Bool) (a : Bool) := xor q a
example : (run δ (fun _ a => a) false [true]).2=(run δ (fun _ a => a) true [true]).2 := rfl
example : (run δ (fun _ a => a) false [true]).1≠(run δ (fun _ a => a) true [true]).1 := by decide
example : advance δ (fun q _ => q) Finset.univ = ∅ := by
  classical
  ext ⟨x,y⟩; simp [advance]; grind

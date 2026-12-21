/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.MealyHiddenPairHomingHorizon
public meta import CSLibExt.Computability.Automata.MealyHiddenPairHomingHorizon

open HomingLag Cslib.Automata
private def M : MealyMachine Bool Bool Bool := ⟨fun q a => (xor q a, a), false⟩
example : M.runOut false [true] = M.runOut true [true] := rfl
example : M.runState false [true] ≠ M.runState true [true] := by decide
private def N : MealyMachine Bool Bool Bool := ⟨fun q a => (xor q a, q), false⟩
example : advance N Finset.univ = ∅ := by
  classical
  ext ⟨x,y⟩; simp [advance, N]; grind

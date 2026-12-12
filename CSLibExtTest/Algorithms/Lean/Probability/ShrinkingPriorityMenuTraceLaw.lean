/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ShrinkingPriorityMenuTraceLaw
public meta import CSLibExt.Algorithms.Lean.Probability.ShrinkingPriorityMenuTraceLaw

open PriorityPeel Finset Equiv
private def menu : List (Finset (Fin 4) × Fin 4) := [(univ,1),({0,2},2)]
example : Legal univ menu := by simp [menu,Legal]; decide
#guard (Finset.univ.filter (fun p : Perm (Fin 4) =>
  (∀ i : Fin 4,p 1≤p i) ∧ p 2≤p 0)).card == 3

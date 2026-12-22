/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.ComparisonRankWindowUncrossing
public meta import CSLibExt.Complexity.BooleanFunctions.ComparisonRankWindowUncrossing

open RankWindow Finset
-- Rank windows [0,1], [0,1], [2,2] allow an inverted matching as well as an ordered one.
example : ∃ p : Equiv.Perm (Fin 3), (∀ i, p i ∈ univ.filter (fun j : Fin 3 =>
    (if i=2 then 2 else 0) ≤ j.val ∧ j.val ≤ (if i=2 then 2 else 1))) ∧ p 0 < p 1 := by
  obtain ⟨p,h,ord⟩ := (feasible (fun i j : Fin 3 => i=0 ∧ j=1)
    (fun i => if i=2 then 2 else 0) (fun i => if i=2 then 2 else 1)
    (by decide) (by decide)).1 (by decide)
  exact ⟨p,h,ord 0 1 ⟨rfl,rfl⟩⟩

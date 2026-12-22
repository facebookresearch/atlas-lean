/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SharedPriorityTwoWinnerLaw
public meta import CSLibExt.Algorithms.Lean.Probability.SharedPriorityTwoWinnerLaw

import Mathlib.Tactic

open TwoWinner
#guard win ({0,1} : Finset Nat) [2,1,0] == some 1
#guard win ({1,2} : Finset Nat) [2,1,0] == some 2
private def A : Finset Nat := {0,1}
private def B : Finset Nat := {1,2}
example : (3:Rat)*mean (A ∪ B).card (A ∪ B)
    (fun w => if win A w=some 1 ∧ win B w=some 1 then 1 else 0)=1 := by
  have z := (joint A B ⟨0,by decide⟩ ⟨2,by decide⟩).2.2.1 1 (by decide) 1 (by decide)
  simpa [A,B] using z
example : (3:Rat)*mean (A ∪ B).card (A ∪ B)
    (fun w => if win A w=some 0 ∧ win B w=some 1 then 1 else 0)=1/2 := by
  have z := (joint A B ⟨0,by decide⟩ ⟨2,by decide⟩).2.2.1 0 (by decide) 1 (by decide)
  norm_num [A,B] at z ⊢; exact z

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DeckPermutationOneShot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory Finset

-- Four positions, two messages, and weights 4,3,2,1 (in tenths).
-- Optimal summed success is fourteen tenths, hence average success 7/10.
example : let w : Bool × Bool → ℝ := fun y => if y.1 then (if y.2 then 4 else 3)
      else (if y.2 then 2 else 1)
    IsGreatest {v : ℝ | ∃ (π : Bool → Equiv.Perm (Bool × Bool)) (g : Bool × Bool → Bool),
      (∑ y,w (π (g y) y)) = v} 14 := by
  intro w
  have h := deck_permutation_one_shot true w 3 (by intro j; cases j <;> norm_num [w])
    (by intro i ne j; cases i <;> cases j <;> norm_num [w] at *)
  convert h using 1; norm_num [w,Fintype.sum_bool]

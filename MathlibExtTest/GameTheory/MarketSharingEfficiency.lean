/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MarketSharingEfficiency
import Mathlib.Tactic

open MathlibExt.GameTheory.MarketSharing Finset

-- A crowded location pays one to each team. A deviator who takes an empty location also
-- receives one. The extremal equilibrium need not be strict.
private def values : Fin 3 → ℝ := ![3,1,1]
private def crowded (_ : Fin 3) : Fin 3 := 0

private theorem earn (i j : Fin 3) :
    (game values).payoff i (Function.update crowded i j) = 1 := by
  let s := Function.update crowded i j
  have sj : s i = j := Function.update_self ..
  change values (s i) / (univ.filter fun x => s x = s i).card = 1
  rw [sj]
  by_cases h : j = 0
  · have all : univ.filter (fun x => s x = j) = univ := by
      ext x; by_cases same : x = i <;> simp [s,crowded,same,Function.update,h]
    rw [all,h]; norm_num [values]
  · have single : univ.filter (fun x => s x = j) = {i} := by
      ext x; by_cases same : x = i <;> simp [s,crowded,same,Ne.symm h,Function.update]
    rw [single,card_singleton]; fin_cases j <;> norm_num [values] at *

example : (game values).IsNash crowded := by intro i j; rw [earn,earn]

example : welfare values crowded = 3 ∧ welfare values (id : Fin 3 → Fin 3) = 5 := by
  have single : univ.image crowded = {0} := by decide
  constructor
  · unfold welfare; rw [single,sum_singleton]; rfl
  · unfold welfare; norm_num [Fin.sum_univ_three,values]

-- The unilateral-deviation sum may count an empty city more than once. It is not the sum
-- of utilities after all three teams move simultaneously.
example : let d : Fin 3 → Fin 3 := ![1,1,2]
    (∑ i, (game values).payoff i (Function.update crowded i (d i))) = 3 := by
  intro d; simp [earn]

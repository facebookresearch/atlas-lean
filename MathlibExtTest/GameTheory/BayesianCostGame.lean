/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BayesianCostGame
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! # Tests for Bayesian cost games with independent finite types -/

open scoped BigOperators
open Finset

namespace MathlibExt.GameTheory

private noncomputable def biased (heavy : Bool) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b = heavy then 3 / 4 else 1 / 4)) <| by
    cases heavy <;> rw [Fintype.sum_bool]
    · change ENNReal.ofReal (1 / 4) + ENNReal.ofReal (3 / 4) = 1
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · change ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

private noncomputable def matchingGame (p : PMF Bool) :
    IndependentBayesianCostGame Bool (fun _ ↦ Bool) (fun _ ↦ Bool) where
  prior i := if i then biased true else p
  cost i t a := if i then 2 else if a false = (t ^^ a true) then 0 else 4

-- Both factors are nontrivial: P(true, true) = (1/4)(3/4), not either marginal.
example : (matchingGame (biased false)).jointPrior (fun _ ↦ true) = ENNReal.ofReal (3 / 16) := by
  rw [IndependentBayesianCostGame.jointPrior_apply, Fintype.prod_bool]
  change ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 / 4) = _
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

example : (matchingGame (PMF.pure false)).jointPrior (fun _ ↦ true) = 0 := by
  rw [IndependentBayesianCostGame.jointPrior_apply, Fintype.prod_bool]
  simp [matchingGame]

-- The first player's type `true` has mass zero. The other player reports its own type.
private def plan (i t : Bool) : Bool := if i then t else !t
private def offSupportDeviation (i t : Bool) : Bool := if i then t else true

-- `true` occurs with probability 3/4 for player `true`. At own type `true`, player `false`
-- wants the opposite action: playing `false` costs (1/4) * 4, and playing `true` costs (3/4) * 4.
private theorem firstInterim (s : Bool → Bool → Bool) (hs : ∀ t, s true t = t) (t a : Bool) :
    (matchingGame (PMF.pure false)).interimCost s false t a = if a = !t then 1 else 3 := by
  rw [IndependentBayesianCostGame.interimCost_eq_sum, sum_filter,
    ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type,
    show (univ : Finset Bool).erase false = {true} by decide]
  cases t <;> cases a <;>
    norm_num [Fintype.sum_bool, Equiv.boolArrowEquivProd, matchingGame, biased,
      Function.update_of_ne, hs, ENNReal.toReal_ofReal]

private theorem secondInterim (s : Bool → Bool → Bool) (t a : Bool) :
    (matchingGame (PMF.pure false)).interimCost s true t a = 2 := by
  rw [IndependentBayesianCostGame.interimCost_eq_sum, sum_filter,
    ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
  cases t <;>
    norm_num [Fintype.sum_bool, Fintype.univ_bool, Equiv.boolArrowEquivProd, matchingGame,
      PMF.pure_apply_self, PMF.pure_apply_of_ne]

-- This plan minimizes cost at each type, even though the first player's type `true` never occurs.
example : (matchingGame (PMF.pure false)).IsPureBayesNash plan := by
  rw [IndependentBayesianCostGame.isPureBayesNash_iff]
  intro i t a
  cases i
  · rw [firstInterim plan (fun _ ↦ rfl), firstInterim plan (fun _ ↦ rfl)]
    cases t <;> cases a <;> norm_num [plan]
  · rw [secondInterim, secondInterim]

-- Changing only the zero-mass type's action from `false` to `true` destroys equilibrium.
example : ¬(matchingGame (PMF.pure false)).IsPureBayesNash offSupportDeviation := by
  intro h
  have hdev := (IndependentBayesianCostGame.isPureBayesNash_iff _ _).1 h false true false
  rw [firstInterim offSupportDeviation (fun _ ↦ rfl),
    firstInterim offSupportDeviation (fun _ ↦ rfl)] at hdev
  norm_num [offSupportDeviation] at hdev

-- Ex-post costs at the same zero-mass type profile: (0 + 2) for a match, (4 + 2) otherwise.
example : (matchingGame (PMF.pure false)).socialCost (fun _ ↦ true) id = 2 := by
  rw [IndependentBayesianCostGame.socialCost_eq_sum, Fintype.sum_bool]
  norm_num [matchingGame]

example : (matchingGame (PMF.pure false)).socialCost (fun _ ↦ true) (fun _ ↦ true) = 6 := by
  rw [IndependentBayesianCostGame.socialCost_eq_sum, Fintype.sum_bool]
  norm_num [matchingGame]

-- There is no action Fintype requirement. With no opponents there is one profile of other types,
-- and the interim cost equals the cost of the selected natural number action.
private noncomputable def solo : IndependentBayesianCostGame Unit (fun _ ↦ Unit) (fun _ ↦ ℕ) where
  prior _ := PMF.pure ()
  cost _ _ a := a ()

example : solo.interimCost (fun _ _ ↦ 3) () () 7 = 7 := by
  rw [IndependentBayesianCostGame.interimCost_eq_sum, sum_filter, Fintype.sum_unique]
  simp [solo]

end MathlibExt.GameTheory

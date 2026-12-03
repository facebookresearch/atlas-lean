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
private theorem firstInterim (p : PMF Bool) (s : Bool → Bool → Bool)
    (hs : ∀ t, s true t = t) (t a : Bool) :
    (matchingGame p).interimCost s false t a = if a = !t then 1 else 3 := by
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
  · rw [firstInterim _ plan (fun _ ↦ rfl), firstInterim _ plan (fun _ ↦ rfl)]
    cases t <;> cases a <;> norm_num [plan]
  · rw [secondInterim, secondInterim]

-- Changing only the zero-mass type's action from `false` to `true` destroys equilibrium.
example : ¬(matchingGame (PMF.pure false)).IsPureBayesNash offSupportDeviation := by
  intro h
  have hdev := (IndependentBayesianCostGame.isPureBayesNash_iff _ _).1 h false true false
  rw [firstInterim _ offSupportDeviation (fun _ ↦ rfl),
    firstInterim _ offSupportDeviation (fun _ ↦ rfl)] at hdev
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

-- Give both players full support, with P(first type = true) = 1/4 and
-- P(second type = true) = 3/4. Enter the joint weights separately on the legacy side.
private noncomputable def legacyPrior (θ : Bool → Bool) : ℝ :=
  (if θ true then 3 / 4 else 1 / 4) * (if θ false then 1 / 4 else 3 / 4)

private theorem legacyPrior_pos (θ : Bool → Bool) : 0 < legacyPrior θ := by
  cases h₀ : θ false <;> cases h₁ : θ true <;> norm_num [legacyPrior, h₀, h₁]

private noncomputable def legacyGame : BayesianGame Bool (fun _ ↦ Bool) (fun _ ↦ Bool) where
  prior := legacyPrior
  prior_nonneg θ := (legacyPrior_pos θ).le
  prior_sum := by
    rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, Equiv.boolArrowEquivProd, legacyPrior]
  prior_pos i t := sum_pos (fun θ _ ↦ legacyPrior_pos θ) ⟨fun _ ↦ t, by simp⟩
  utility i θ a := -(matchingGame (biased false)).cost i (θ i) a
  action_nonempty _ := ⟨false⟩

private theorem legacyPrior_eq (θ : Bool → Bool) :
    legacyGame.prior θ = ((matchingGame (biased false)).jointPrior θ).toReal := by
  rw [IndependentBayesianCostGame.jointPrior_apply, Fintype.prod_bool, ENNReal.toReal_mul]
  cases h₀ : θ false <;> cases h₁ : θ true <;>
    norm_num [legacyGame, legacyPrior, matchingGame, biased, h₀, h₁, ENNReal.toReal_ofReal]

private theorem fullSupportCostEquilibrium : (matchingGame (biased false)).IsPureBayesNash plan := by
  rw [IndependentBayesianCostGame.isPureBayesNash_iff]
  intro i t a
  cases i
  · rw [firstInterim _ plan (fun _ ↦ rfl), firstInterim _ plan (fun _ ↦ rfl)]
    cases t <;> cases a <;> norm_num [plan]
  · rw [IndependentBayesianCostGame.interimCost_eq_sum,
      IndependentBayesianCostGame.interimCost_eq_sum]
    simp [matchingGame]

-- This time the altered plan plays `true` at a positive-mass type. Switching to `false`
-- lowers its cost from 3 to 1.
example : (matchingGame (biased false)).interimCost offSupportDeviation false true false <
    (matchingGame (biased false)).interimCost offSupportDeviation false true true := by
  rw [firstInterim _ offSupportDeviation (fun _ ↦ rfl),
    firstInterim _ offSupportDeviation (fun _ ↦ rfl)]
  norm_num

-- Independently sum the legacy utilities over the two profiles in each type's fiber.
-- The weighted scores are the own-type mass times -1 for the best action or -3 otherwise.
private theorem legacyWeightedFirst (s : Bool → Bool → Bool) (hs : ∀ t, s true t = t) (t : Bool) :
    legacyGame.condInterim s false t * legacyGame.marginal false t =
      (if t then 1 / 4 else 3 / 4) * (if s false t = !t then -1 else -3) := by
  rw [legacyGame.condInterim_mul_marginal_eq_sum, sum_filter,
    ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
  cases t <;> cases ha : s false _ <;>
    norm_num [Fintype.sum_bool, Equiv.boolArrowEquivProd, legacyGame, legacyPrior, matchingGame,
      hs, ha]

example : legacyGame.IsBayesNash plan := by
  rw [legacyGame.isBayesNash_iff]
  intro i t a
  rw [← mul_le_mul_iff_left₀ (legacyGame.marginal_pos i t)]
  cases i
  · have h (q : Bool) : (Function.update plan false (fun _ ↦ a)) true q = q := by
      simp [plan]
    rw [legacyWeightedFirst _ h, legacyWeightedFirst plan (fun _ ↦ rfl)]
    cases t <;> cases a <;> norm_num [plan]
  · rw [legacyGame.condInterim_mul_marginal_eq_sum, legacyGame.condInterim_mul_marginal_eq_sum]
    simp [legacyGame, matchingGame]

-- With the positive marginal factored out, the same deviation raises legacy utility:
-- the unnormalized value increases from -3/4 to -1/4.
example : legacyGame.condInterim offSupportDeviation false true <
    legacyGame.condInterim (Function.update offSupportDeviation false (fun _ ↦ false)) false true := by
  have h (q : Bool) : (Function.update offSupportDeviation false (fun _ ↦ false)) true q = q := by
    simp [offSupportDeviation]
  rw [← mul_lt_mul_iff_left₀ (legacyGame.marginal_pos false true),
    legacyWeightedFirst offSupportDeviation (fun _ ↦ rfl), legacyWeightedFirst _ h]
  norm_num [offSupportDeviation]

-- Client of the interoperability theorem, separate from the two direct checks.
example : legacyGame.IsBayesNash plan :=
  ((matchingGame (biased false)).isPureBayesNash_iff_isBayesNash
    legacyGame legacyPrior_eq (fun _ _ _ ↦ rfl) plan).mp fullSupportCostEquilibrium

end MathlibExt.GameTheory

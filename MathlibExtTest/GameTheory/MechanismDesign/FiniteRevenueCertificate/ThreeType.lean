/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueCertificate.ThreeType
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.MechanismDesign
open FiniteRevenueProgram ThreeTypeRevenue

noncomputable section

private def lottery := menuMechanism .lottery
private def deterministic := menuMechanism .deterministic

example : ExPostFeasible allocationValue (ofMechanism deterministic) ∧
    revenueRow typePrior (ofMechanism deterministic) = 7 / 2 ∧
    revenueCertificate.bound ExPostUpperRow.rhs = 7 / 2 ∧
    exPostOPT allocationValue typePrior = 7 / 2 := by
  exact ⟨menuPoint_exPostFeasible _, (revenueRow_menuPoint _).trans deterministic_revenue,
    revenueCertificate_bound, exPostOPT_eq⟩

example : BayesFeasible allocationValue typePrior (ofMechanism deterministic) ∧
    bayesRevenueCertificate.bound BayesUpperRow.rhs = 7 / 2 ∧
    bayesOPT allocationValue typePrior typePrior_nonneg typePrior_sum = 7 / 2 := by
  exact ⟨bayesFeasible_of_exPostFeasible _ _ typePrior_nonneg typePrior_sum
    (menuPoint_exPostFeasible _), bayesRevenueCertificate_bound, bayesOPT_eq⟩

example : ExPostFeasible allocationValue (ofMechanism lottery) ∧
    revenueRow typePrior (ofMechanism lottery) = 25 / 8 ∧
    revenueRow typePrior (ofMechanism lottery) < exPostOPT allocationValue typePrior := by
  exact ⟨menuPoint_exPostFeasible _, (revenueRow_menuPoint _).trans lottery_revenue,
    lotteryPoint_lt_opt⟩

-- Check ordered marginals and charges, not just the invariant total revenue.
example : ((marginalRule lottery .left).alloc .first, (marginalRule lottery .left).alloc .second,
    (marginalRule lottery .left).payment) = (1 / 2, 0, 1 / 2) := by
  rw [lottery, marginalRule_menuMechanism]
  norm_num [menuRule, chosen, menuOutcome, gets, charge, indicator, coinMean]

example : ((marginalRule lottery .right).alloc .first, (marginalRule lottery .right).alloc .second,
    (marginalRule lottery .right).payment) = (0, 1, 2) := by
  rw [lottery, marginalRule_menuMechanism]
  norm_num [menuRule, chosen, menuOutcome, gets, charge, indicator, coinMean]

-- The two labeled low participation rows have different slack in the lottery menu.
example : exPostIRRow allocationValue () (profile .left) (ofMechanism lottery) = -(1 / 2) := by
  simp only [exPostIRRow, LinearMap.neg_apply, utilityRow_ofMechanism]
  change -FiniteRevenueProgram.utility allocationValue () .left (lottery (profile .left)) = _
  rw [← utility_marginalRule, lottery, marginalRule_menuMechanism]
  norm_num [ThreeTypeRevenue.utility, value, menuRule, chosen, menuOutcome, gets, charge,
    indicator, coinMean]

example : exPostIRRow allocationValue () (profile .right) (ofMechanism lottery) = 0 := by
  simp only [exPostIRRow, LinearMap.neg_apply, utilityRow_ofMechanism]
  change -FiniteRevenueProgram.utility allocationValue () .right (lottery (profile .right)) = _
  rw [← utility_marginalRule, lottery, marginalRule_menuMechanism]
  norm_num [ThreeTypeRevenue.utility, value, menuRule, chosen, menuOutcome, gets, charge,
    indicator, coinMean]

example : menuAllocation .lottery .outside false = (fun _ ↦ none) ∧
    charge .lottery .outside false = 0 ∧
    menuAllocation .lottery .bundle true = (fun _ ↦ some ()) ∧
    charge .lottery .bundle true = 5 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

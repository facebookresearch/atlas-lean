/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BayesianSmoothness

/-!
# Tests for smoothness with independent types

A concrete two-player game with binary types and binary actions: each player pays one
plus one more when its own action differs from its own type. The optimal choice function
and a pure Bayes–Nash equilibrium both play each player's type, the expected optimum
and the expected equilibrium cost are both two, and smoothness holds with `lam = 1`
and `mu = 1 / 2` but fails for `lam = mu = 1 / 4`.
-/

public section

open scoped BigOperators
open Finset

namespace MathlibExtTest.GameTheory.BayesianSmoothness

noncomputable def testGame :
    MathlibExt.GameTheory.IndependentBayesianCostGame (Fin 2) (fun _ ↦ Fin 2)
      (fun _ ↦ Fin 2) where
  prior := fun _ ↦ PMF.ofFintype (fun _ ↦ (1 / 2 : ENNReal)) (by
    rw [Fin.sum_univ_two]
    exact ENNReal.add_halves 1)
  cost := fun i t a ↦ 1 + (if a i = t then (0 : ℝ) else 1)

def testOpt : ((i : Fin 2) → Fin 2) → (i : Fin 2) → Fin 2 := fun θ ↦ θ

def testPlan : (i : Fin 2) → Fin 2 → Fin 2 := fun _ t ↦ t

private theorem test_opt_pointwise (θ : (i : Fin 2) → Fin 2) :
    testGame.socialCost θ (testOpt θ) = 2 := by
  rw [testGame.socialCost_eq_sum, Fin.sum_univ_two]
  change (1 + (if θ 0 = θ 0 then (0 : ℝ) else 1))
      + (1 + (if θ 1 = θ 1 then 0 else 1)) = 2
  rw [ite_eq_left rfl, ite_eq_left rfl]
  norm_num

private theorem test_eq_pointwise (θ : (i : Fin 2) → Fin 2) :
    testGame.socialCost θ (fun i ↦ testPlan i (θ i)) = 2 := by
  rw [testGame.socialCost_eq_sum, Fin.sum_univ_two]
  change (1 + (if θ 0 = θ 0 then (0 : ℝ) else 1))
      + (1 + (if θ 1 = θ 1 then 0 else 1)) = 2
  rw [ite_eq_left rfl, ite_eq_left rfl]
  norm_num

private theorem test_opt_le (θ : (i : Fin 2) → Fin 2) (a : (i : Fin 2) → Fin 2) :
    testGame.socialCost θ (testOpt θ) ≤ testGame.socialCost θ a := by
  have hpoint : ∀ i : Fin 2,
      testGame.cost i (θ i) (testOpt θ) ≤ testGame.cost i (θ i) a := by
    intro i
    change (1 : ℝ) + (if θ i = θ i then 0 else 1)
      ≤ 1 + (if a i = θ i then 0 else 1)
    rw [ite_eq_left rfl]
    split_ifs with h <;> norm_num
  rw [testGame.socialCost_eq_sum, testGame.socialCost_eq_sum]
  exact sum_le_sum fun i _ ↦ hpoint i

private theorem test_is_equilibrium : testGame.IsPureBayesNash testPlan := by
  rw [testGame.isPureBayesNash_iff]
  intro i t a
  rw [testGame.interimCost_eq_sum, testGame.interimCost_eq_sum]
  refine sum_le_sum fun θ _ ↦
    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  change (1 : ℝ) + (if Function.update (fun j ↦ θ j) i t i = t then 0 else 1)
    ≤ 1 + (if Function.update (fun j ↦ θ j) i a i = t then 0 else 1)
  rw [Function.update_self, Function.update_self, ite_eq_left rfl]
  split_ifs with h <;> norm_num

private theorem test_smooth : ∀ (θ φ : (i : Fin 2) → Fin 2)
    (a : (i : Fin 2) → Fin 2),
    (∑ i, testGame.cost i (θ i) (Function.update a i (testOpt θ i))) ≤
      1 * testGame.socialCost θ (testOpt θ)
        + (1 / 2 : ℝ) * testGame.socialCost φ a := by
  intro θ φ a
  have hLHS : (∑ i, testGame.cost i (θ i)
      (Function.update a i (testOpt θ i))) = 2 := by
    rw [Fin.sum_univ_two]
    change (1 + (if Function.update a 0 (θ 0) 0 = θ 0 then (0 : ℝ) else 1))
        + (1 + (if Function.update a 1 (θ 1) 1 = θ 1 then 0 else 1)) = 2
    rw [Function.update_self, Function.update_self, ite_eq_left rfl,
      ite_eq_left rfl]
    norm_num
  have hOPT : testGame.socialCost θ (testOpt θ) = 2 := test_opt_pointwise θ
  have hCnonneg : 0 ≤ testGame.socialCost φ a := by
    rw [testGame.socialCost_eq_sum, Fin.sum_univ_two]
    change (0 : ℝ)
      ≤ (1 + (if a 0 = φ 0 then 0 else 1))
        + (1 + (if a 1 = φ 1 then 0 else 1))
    split_ifs <;> norm_num
  rw [hLHS, hOPT]
  linarith [hCnonneg]

private theorem test_joint_mass_one :
    ∑ θ, (testGame.jointPrior θ).toReal = 1 := by
  have hsum : ∑ θ, testGame.jointPrior θ = 1 :=
    (tsum_fintype _).symm.trans testGame.jointPrior.tsum_coe
  calc ∑ θ, (testGame.jointPrior θ).toReal
      = (∑ θ, testGame.jointPrior θ).toReal :=
        (ENNReal.toReal_sum fun θ _ ↦ testGame.jointPrior.apply_ne_top θ).symm
    _ = 1 := by rw [hsum, ENNReal.toReal_one]

/-- The smoothness bound on the concrete game: expected equilibrium cost is at most
twice the expected optimum. -/
theorem test_bound :
    (∑ θ, (testGame.jointPrior θ).toReal
        * testGame.socialCost θ (fun i ↦ testPlan i (θ i)))
      ≤ 2 * ∑ θ, (testGame.jointPrior θ).toReal
        * testGame.socialCost θ (testOpt θ) := by
  have bound :=
    MathlibExt.GameTheory.BayesianSmoothnessWanted.expected_socialCost_le_of_smooth
      testGame testOpt test_opt_le 1 (1 / 2) one_pos (by norm_num) test_smooth
      testPlan test_is_equilibrium
  have hfactor : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [hfactor] at bound
  exact bound

/-- Both expectations in the concrete game equal two. -/
theorem test_values :
    (∑ θ, (testGame.jointPrior θ).toReal
        * testGame.socialCost θ (fun i ↦ testPlan i (θ i))) = 2
    ∧ (∑ θ, (testGame.jointPrior θ).toReal
        * testGame.socialCost θ (testOpt θ)) = 2 := by
  have hE : (∑ θ, (testGame.jointPrior θ).toReal
      * testGame.socialCost θ (fun i ↦ testPlan i (θ i))) = 2 := by
    simp only [test_eq_pointwise]
    rw [← sum_mul, test_joint_mass_one, one_mul]
  have hOPT : (∑ θ, (testGame.jointPrior θ).toReal
      * testGame.socialCost θ (testOpt θ)) = 2 := by
    simp only [test_opt_pointwise]
    rw [← sum_mul, test_joint_mass_one, one_mul]
  exact ⟨hE, hOPT⟩

/-- The numeric content of the bound on the concrete game. -/
theorem test_numeric_check : (2 : ℝ) ≤ 2 * 2 := by
  have bound2 := test_bound
  rw [test_values.1, test_values.2] at bound2
  exact bound2

/-- The smoothness parameters cannot be lowered arbitrarily: the inequality fails
for `lam = mu = 1 / 4`. -/
theorem test_params_sharp :
    ¬ ∀ (θ φ : (i : Fin 2) → Fin 2) (a : (i : Fin 2) → Fin 2),
      (∑ i, testGame.cost i (θ i) (Function.update a i (testOpt θ i))) ≤
        (1 / 4 : ℝ) * testGame.socialCost θ (testOpt θ)
          + (1 / 4 : ℝ) * testGame.socialCost φ a := by
  intro h
  have hconcrete := h (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
  have hLHS : (∑ i, testGame.cost i ((fun _ ↦ (0 : Fin 2)) i)
      (Function.update (fun _ ↦ (1 : Fin 2)) i (testOpt (fun _ ↦ 0) i))) = 2 := by
    rw [Fin.sum_univ_two]
    change (1 + (if Function.update (fun _ ↦ (1 : Fin 2)) 0 0 0 = 0
        then (0 : ℝ) else 1))
        + (1 + (if Function.update (fun _ ↦ (1 : Fin 2)) 1 0 1 = 0
          then 0 else 1)) = 2
    rw [Function.update_self, Function.update_self, ite_eq_left rfl]
    norm_num
  have hOPTc : testGame.socialCost (fun _ ↦ (0 : Fin 2))
      (testOpt (fun _ ↦ 0)) = 2 :=
    test_opt_pointwise _
  have h10 : ((1 : Fin 2) ≠ 0) := by decide
  have hCc : testGame.socialCost (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))
      = 4 := by
    rw [testGame.socialCost_eq_sum, Fin.sum_univ_two]
    change (1 + (if (1 : Fin 2) = 0 then (0 : ℝ) else 1))
        + (1 + (if (1 : Fin 2) = 0 then 0 else 1)) = 4
    simp only [h10, ite_false]
    norm_num
  rw [hLHS, hOPTc, hCc] at hconcrete
  norm_num at hconcrete

end MathlibExtTest.GameTheory.BayesianSmoothness

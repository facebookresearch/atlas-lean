/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.IndividualFairnessLP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Concrete checks for the fairness LP on two individuals and two outcomes, with the
discrete task metric and the 0-1 classification loss: the identity classifier is
fair and optimal with expected loss `0`, the optimum is attained, the identity
classifier lifts to a feasible slack pair, and the variable/constraint counts are
`12` and `26`.
-/

open Cslib.MachineLearning.IndividualFairness MathlibExt.Probability.FiniteTransport
open MathlibExt.Probability.MarkovMixing (tvDist)
open scoped BigOperators

namespace FairnessLPTest

def d01 : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1
def ind : Fin 2 → Fin 2 → ℝ := fun x o => if x = o then 1 else 0
def loss01 : Fin 2 → Fin 2 → ℝ := fun x a => if x = a then 0 else 1

theorem ind_fair : IsLipschitzFair d01 ind := by
  refine ⟨fun x => ⟨fun o => ?_, ?_⟩, fun x y => ?_⟩
  · fin_cases x <;> fin_cases o <;> simp [ind]
  · fin_cases x <;> simp [ind]
  · fin_cases x <;> fin_cases y <;> norm_num [tvDist, ind, d01, Fin.sum_univ_two]

theorem expectedLoss_ind : expectedLoss loss01 ind = 0 := by
  simp [expectedLoss, Fin.sum_univ_two, ind, loss01]

def lossW : Fin 2 → Fin 2 → ℝ := fun x a => if x = a ∧ x = 1 then 2 else 0

/-- The uniform average is visible on a nonzero loss: deterministic rows with losses
`0` and `2` give expected loss `1`, not `2`. -/
example : expectedLoss lossW ind = 1 := by
  simp [expectedLoss, Fin.sum_univ_two, ind, lossW]

theorem expectedLoss_nonneg {M : Fin 2 → Fin 2 → ℝ} (hM : IsLipschitzFair d01 M) :
    0 ≤ expectedLoss loss01 M := by
  rw [expectedLoss]
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg ((hM.1 x).1 a)
  fin_cases x <;> fin_cases a <;> norm_num [loss01]

/-- The fairness optimum for the 0-1 loss under the discrete metric is `0`. -/
theorem fairnessOpt_loss01 : fairnessOpt d01 loss01 = 0 := by
  have : Nonempty {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair d01 M} := ⟨⟨ind, ind_fair⟩⟩
  have hbdd : BddBelow (Set.range fun M : {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair d01 M} =>
      expectedLoss loss01 M.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact expectedLoss_nonneg M.2
  refine le_antisymm ?_ (le_ciInf fun M => expectedLoss_nonneg M.2)
  exact le_trans (ciInf_le hbdd ⟨ind, ind_fair⟩) (le_of_eq expectedLoss_ind)

/-- Attainment applies: some fair classifier has expected loss `fairnessOpt d01 loss01`. -/
example : ∃ M, IsLipschitzFair d01 M ∧ expectedLoss loss01 M = fairnessOpt d01 loss01 :=
  exists_isLipschitzFair_expectedLoss_eq_fairnessOpt (fun x y => by
    fin_cases x <;> fin_cases y <;> norm_num [d01]) loss01

/-- The identity classifier lifts to a feasible slack pair with the absolute slacks. -/
example : IsSlackFeasible d01 ind (fun x y a => |ind x a - ind y a|) :=
  isSlackFeasible_abs ind_fair

/-- The projection characterization at the identity classifier. -/
example : (∀ x a, 0 ≤ ind x a) ∧ (∀ x, ∑ a, ind x a = 1) ∧
    ∃ t : Fin 2 → Fin 2 → Fin 2 → ℝ, (∀ x y a, ind x a - ind y a ≤ t x y a) ∧
      (∀ x y a, ind y a - ind x a ≤ t x y a) ∧ ∀ x y, ∑ a, t x y a ≤ 2 * d01 x y :=
  isLipschitzFair_iff_exists_slack.mp ind_fair

/-- Variable count: `2 * 2 + 2 * 2 * 2 = 12`. -/
example : Fintype.card (SlackVar (Fin 2) (Fin 2)) = 12 := by
  rw [card_slackVar]
  norm_num [Fintype.card_fin]

/-- Constraint count: `2 * 2 + 2 + 2 * (2 * 2 * 2) + 2 * 2 = 26`. -/
example : Fintype.card (SlackCon (Fin 2) (Fin 2)) = 26 := by
  rw [card_slackCon]
  norm_num [Fintype.card_fin]

/-! Binding case: at distance `1/2` the fairness constraint binds. The optimal
rows are `μ₀ = (3/4, 1/4)` and `μ₁ = (1/4, 3/4)`, the slack sum is `1 = 2 * (1/2)`,
and the optimum is `1/4`. -/

noncomputable def dHalf : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1 / 2
noncomputable def soft : Fin 2 → Fin 2 → ℝ := fun x o => if x = o then 3 / 4 else 1 / 4

theorem soft_fair : IsLipschitzFair dHalf soft := by
  refine ⟨fun x => ⟨fun o => ?_, ?_⟩, fun x y => ?_⟩
  · fin_cases x <;> fin_cases o <;> norm_num [soft]
  · fin_cases x <;> simp [soft] <;> norm_num
  · fin_cases x <;> fin_cases y <;> norm_num [tvDist, soft, dHalf, Fin.sum_univ_two]

theorem expectedLoss_soft : expectedLoss loss01 soft = 1 / 4 := by
  simp [expectedLoss, Fin.sum_univ_two, soft, loss01]
  norm_num

theorem quarter_le_expectedLoss {M : Fin 2 → Fin 2 → ℝ} (hM : IsLipschitzFair dHalf M) :
    1 / 4 ≤ expectedLoss loss01 M := by
  have h01 := hM.2 0 1
  have hs0 := (hM.1 0).2
  have hs1 := (hM.1 1).2
  simp only [Fin.sum_univ_two] at hs0 hs1
  rw [tvDist, Fin.sum_univ_two] at h01
  have heq : |M 0 1 - M 1 1| = |M 0 0 - M 1 0| := by
    have h1 : M 0 1 = 1 - M 0 0 := by linarith
    have h2 : M 1 1 = 1 - M 1 0 := by linarith
    rw [h1, h2]
    rw [show (1 : ℝ) - M 0 0 - (1 - M 1 0) = -(M 0 0 - M 1 0) by ring, abs_neg]
  rw [heq] at h01
  have hd : dHalf 0 1 = 1 / 2 := by norm_num [dHalf]
  rw [hd] at h01
  have habs : |M 0 0 - M 1 0| ≤ 1 / 2 := by linarith
  have hle : M 0 0 - M 1 0 ≤ 1 / 2 := le_trans (le_abs_self _) habs
  have hform : expectedLoss loss01 M = (1 / 2 : ℝ) * (M 0 1 + M 1 0) := by
    simp [expectedLoss, Fin.sum_univ_two, loss01]
  rw [hform]
  have h01' : M 0 1 = 1 - M 0 0 := by linarith
  rw [h01']
  linarith

/-- At distance `1/2` the fairness optimum for the 0-1 loss is `1/4`. -/
theorem fairnessOpt_dHalf : fairnessOpt dHalf loss01 = 1 / 4 := by
  have : Nonempty {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair dHalf M} :=
    ⟨⟨soft, soft_fair⟩⟩
  have hbdd : BddBelow (Set.range fun M : {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair dHalf M} =>
      expectedLoss loss01 M.1) := by
    refine ⟨1 / 4, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact quarter_le_expectedLoss M.2
  refine le_antisymm ?_ (le_ciInf fun M => quarter_le_expectedLoss M.2)
  exact le_trans (ciInf_le hbdd ⟨soft, soft_fair⟩) (le_of_eq expectedLoss_soft)

/-- Infeasible totalization: for `d ≡ -1` no classifier is fair, and the optimum is `0`
even though the constant loss is `1`. -/
theorem fairnessOpt_neg :
    fairnessOpt (fun _ _ : Fin 1 => (-1 : ℝ)) (fun _ _ : Fin 1 => (1 : ℝ)) = 0 := by
  unfold fairnessOpt
  have : IsEmpty {M : Fin 1 → Fin 1 → ℝ //
      IsLipschitzFair (fun _ _ : Fin 1 => (-1 : ℝ)) M} :=
    ⟨fun ⟨M, hM⟩ => by
      have h1 := hM.2 0 0
      have h0 := tvDist_nonneg (M 0) (M 0)
      simp only at h1
      linarith⟩
  exact Real.iInf_of_isEmpty _

end FairnessLPTest

#print axioms FairnessLPTest.fairnessOpt_loss01
#print axioms exists_isLipschitzFair_expectedLoss_eq_fairnessOpt
#print axioms isSlackFeasible_iff
#print axioms isLipschitzFair_iff_exists_slack
#print axioms fairnessOpt_eq_iInf_slack
#print axioms expectedLoss_eq_fairnessOpt_of_isSlackFeasible
#print axioms isSlackFeasible_abs_and_le_of_expectedLoss_eq_fairnessOpt
#print axioms FairnessLPTest.fairnessOpt_dHalf
#print axioms FairnessLPTest.fairnessOpt_neg

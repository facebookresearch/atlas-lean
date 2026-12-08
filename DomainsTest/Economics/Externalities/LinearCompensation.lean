/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.LinearCompensation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The liabilities of linear compensation always sum to the target total contribution, and when
every player applies linear compensation the contributions stay at the targets. On a game with
three players, one period in which player `0` contributes nothing raises its liability and lowers
the others'. -/

open MathlibExt.GameTheory.DiscountedRepeatedGame Domains.Economics.LinearCompensation

namespace LinearCompensationTest

variable {ι : Type*} [Fintype ι]

-- After every history, the liabilities sum to the target total contribution.
private theorem sum_liability (P : RepeatedPublicGoodGame ι) (α : ℝ) :
    ∀ h, ∑ i, P.liability α h i = P.QStar
  | [] => P.sum_qStar
  | q :: h => by
    simp only [RepeatedPublicGoodGame.liability]
    rw [Finset.sum_add_distrib, P.sum_qStar, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases eq_or_ne (Fintype.card ι : ℝ) 0 with hn | hn
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hn)
      simp [Finset.univ_eq_empty]
    · rw [meanShortfall, mul_div_cancel₀ _ hn, sub_self, mul_zero, add_zero]

-- If every player applies linear compensation, the liabilities are the targets after every
-- period: nobody falls short.
private theorem liability_cons_of_isLinC (P : RepeatedPublicGoodGame ι) {α : ℝ}
    {σ : Policy (fun _ : ι => ℝ)} (hσ : ∀ i, P.IsLinC α σ i) (h : History (fun _ : ι => ℝ)) :
    P.liability α (σ h :: h) = P.qStar := by
  have hq : σ h = P.liability α h := funext fun i => (hσ i).2 h
  have hd : ∀ i, shortfall (P.liability α h) (σ h) i = 0 := fun i => by
    simp [shortfall, hq]
  funext i
  simp only [RepeatedPublicGoodGame.liability, hd, meanShortfall, Finset.sum_const_zero, zero_div,
    sub_zero, mul_zero, add_zero]

private theorem liability_historyAt (P : RepeatedPublicGoodGame ι) {α : ℝ}
    {σ : Policy (fun _ : ι => ℝ)} (hσ : ∀ i, P.IsLinC α σ i) :
    ∀ (n : ℕ) (h : History (fun _ : ι => ℝ)), P.liability α h = P.qStar →
      P.liability α (historyAt σ h n) = P.qStar
  | 0, _, hh => hh
  | n + 1, h, _ => liability_historyAt P hσ n (σ h :: h) (liability_cons_of_isLinC P hσ h)

-- When every player applies linear compensation, every player contributes its target in every
-- period of the play from the start.
example (P : RepeatedPublicGoodGame ι) {α : ℝ} {σ : Policy (fun _ : ι => ℝ)}
    (hσ : ∀ i, P.IsLinC α σ i) (t : ℕ) : σ (historyAt σ [] t) = P.qStar := by
  funext i
  rw [(hσ i).2, liability_historyAt P hσ t [] rfl]

/-- Three players with benefits `f i Q = Q`, total costs `g Q = exp Q - 1`, costs and cost
sensitivity `0`, discount factor `1 / 2` and targets `1`. -/
private noncomputable def game : RepeatedPublicGoodGame (Fin 3) where
  f _ := id
  g Q := Real.exp Q - 1
  c _ _ _ := 0
  γ _ := 0
  δ := 1 / 2
  qStar _ := 1
  QStar := 3
  differentiable_f _ := differentiable_id
  differentiable_deriv_f _ := by
    rw [deriv_id']
    exact differentiable_const 1
  differentiable_g := Real.differentiable_exp.sub_const 1
  differentiable_deriv_g := by
    have h : deriv (fun Q => Real.exp Q - 1) = Real.exp := funext fun Q => by
      rw [deriv_sub_const, Real.deriv_exp]
    rw [h]
    exact Real.differentiable_exp
  f_zero _ := rfl
  g_zero := by simp
  deriv_f_pos _ Q := by simp
  deriv_deriv_f_nonpos _ Q := by simp
  deriv_g_pos Q := by
    rw [deriv_sub_const, Real.deriv_exp]
    exact Real.exp_pos Q
  deriv_deriv_g_pos Q := by
    have h : deriv (fun Q => Real.exp Q - 1) = Real.exp := funext fun Q => by
      rw [deriv_sub_const, Real.deriv_exp]
    rw [h, Real.deriv_exp]
    exact Real.exp_pos Q
  cost_sub_cost_sub_le _ _ _ _ _ := by simp
  le_cost_add_sub_cost _ _ _ _ _ := by simp
  cost_eq_zero_of_nonpos _ _ _ _ := rfl
  δ_pos := by norm_num
  δ_lt_one := by norm_num
  sum_qStar := by norm_num

-- With compensation factor `2`, after a period in which player `0` contributes `0` and the others
-- their targets, the shortfalls are `1, 0, 0`, the mean shortfall is `1 / 3`, and the liabilities
-- become `1 + 2 * (1 - 1 / 3) = 7 / 3` for player `0` and `1 + 2 * (0 - 1 / 3) = 1 / 3` for the
-- others. They still sum to `3`.
example : game.liability 2 [![0, 1, 1]] = ![7 / 3, 1 / 3, 1 / 3] := by
  funext i
  fin_cases i <;>
    norm_num [RepeatedPublicGoodGame.liability, shortfall, meanShortfall, Fin.sum_univ_three, game]

end LinearCompensationTest
